#!/usr/bin/env -S runhaskell -package-env=-
{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Wall -Werror=incomplete-patterns #-}

{- | Independent H-tree SVG renderer for single-combinator bitstreams
(@.iota@, @.rho@, @.kappa@, @.zeta@).

Uses only GHC boot packages (@base@ and @bytestring@) with zero repository
source imports. Reads packed binary bitstreams (4-byte magic @"IOTA"@,
@"RHO\0"@, @"KAPA"@, or @"ZETA"@ + 4-byte big-endian 'Word32' bit count +
MSB-first packed bytes) and plain ASCII prefix bitstreams (@'0'@/@'1'@ or
Barker @'*'@/@'i'@).

Usage:
  @runhaskell -package-env=- scripts/render-htree.hs INPUT.{iota,rho,kappa,zeta} [-o OUT.svg] [--size 800] [--theme light|dark]@
-}
module Main (main) where

import Data.Bits (shiftL, shiftR, testBit, (.&.), (.|.))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BSC
import Data.Char (isSpace, toLower)
import Data.List (isSuffixOf, stripPrefix)
import Data.Word (Word32, Word8)
import Numeric (showFFloat)
import System.Environment (getArgs)
import System.Exit (exitFailure, exitSuccess)
import System.IO (IOMode (WriteMode), hPutStr, hPutStrLn, hSetEncoding, stderr, stdout, utf8, withFile)
import Text.Read (readMaybe)

data Basis = BasisIota | BasisRho | BasisKappa | BasisZeta deriving (Eq, Show)

data Theme = ThemeLight | ThemeDark deriving (Eq, Show)

data Tree = Leaf | App !Tree !Tree

data Opts = Opts
    { optInput :: !(Maybe FilePath)
    , optOutput :: !(Maybe FilePath)
    , optSize :: !Double
    , optTheme :: !Theme
    }

data Palette = Palette
    { palBg :: !String
    , palInk :: !String
    , palDim :: !String
    , palAccent :: !String
    }

data Box = Box !Double !Double !Double !Double

-- | Combinate H-tree constants: shrink < 1/sqrt(2) prevents sibling overlap.
htreeShrink, htreeMinArm, viewBoxSize, viewBoxPad :: Double
htreeShrink = 0.68
htreeMinArm = 42.0
viewBoxSize = 260.0
viewBoxPad = 12.0

usage :: String
usage = "usage: runhaskell -package-env=- scripts/render-htree.hs INPUT.{iota,rho,kappa,zeta} [-o OUT.svg] [--size 800] [--theme light|dark]"

dieMsg :: String -> IO a
dieMsg msg = hPutStrLn stderr ("render-htree: " ++ msg) >> exitFailure

parseArgs :: [String] -> Either String Opts
parseArgs = go (Opts Nothing Nothing 800.0 ThemeLight)
  where
    go o [] = Right o
    go _ ["-o"] = Left "missing path for -o"
    go o ("-o" : p : rest) = go o{optOutput = Just p} rest
    go _ ["--size"] = Left "missing number for --size"
    go o ("--size" : s : rest) = case readMaybe s of
        Just n | n > 0 -> go o{optSize = n} rest
        _ -> Left ("invalid --size: " ++ s)
    go _ ["--theme"] = Left "missing value for --theme"
    go o ("--theme" : t : rest) = case map toLower t of
        "light" -> go o{optTheme = ThemeLight} rest
        "dark" -> go o{optTheme = ThemeDark} rest
        _ -> Left ("invalid --theme: " ++ t ++ " (expected light|dark)")
    go o (arg : rest)
        | Just s <- stripPrefix "--size=" arg = go o ("--size" : s : rest)
        | Just t <- stripPrefix "--theme=" arg = go o ("--theme" : t : rest)
        | arg /= "-" && "-" `isSuffixOf` take 1 arg = Left ("unknown option: " ++ arg)
        | Nothing <- optInput o = go o{optInput = Just arg} rest
        | otherwise = Left ("unexpected extra argument: " ++ arg)

magicIota, magicRho, magicKappa, magicZeta, magicBLC :: BS.ByteString
magicIota = BS.pack [73, 79, 84, 65]
magicRho = BS.pack [82, 72, 79, 0]
magicKappa = BS.pack [75, 65, 80, 65]
magicZeta = BS.pack [90, 69, 84, 65]
magicBLC = BS.pack [66, 76, 67, 0]

basisFromPath :: FilePath -> Basis
basisFromPath path
    | ".rho" `isSuffixOf` low = BasisRho
    | ".kappa" `isSuffixOf` low = BasisKappa
    | ".zeta" `isSuffixOf` low = BasisZeta
    | otherwise = BasisIota
  where
    low = map toLower path

basisLabel :: Basis -> String
basisLabel BasisIota = "Barker ι (BCIWK / SK)"
basisLabel BasisRho = "Rosser ρ (BCIW / IJ)"
basisLabel BasisKappa = "Affine κ (BCK)"
basisLabel BasisZeta = "Linear ζ (BCI)"

palette :: Theme -> Basis -> Palette
palette ThemeLight b =
    Palette "#ffffff" "#18181b" "#5a5a5a" $ case b of
        BasisIota -> "#cc2222"
        BasisRho -> "#1f6feb"
        BasisKappa -> "#238636"
        BasisZeta -> "#7c3aed"
palette ThemeDark b =
    Palette "#111215" "#e4e4e7" "#8a8f98" $ case b of
        BasisIota -> "#f85149"
        BasisRho -> "#58a6ff"
        BasisKappa -> "#3fb950"
        BasisZeta -> "#a78bfa"

readBE32 :: BS.ByteString -> Int -> Word32
readBE32 bs off =
    (fromIntegral (BS.index bs off) `shiftL` 24)
        .|. (fromIntegral (BS.index bs (off + 1)) `shiftL` 16)
        .|. (fromIntegral (BS.index bs (off + 2)) `shiftL` 8)
        .|. fromIntegral (BS.index bs (off + 3))

decodePayload :: Int -> BS.ByteString -> Either String String
decodePayload bitCount payload
    | bitCount <= 0 = Left "packed bitstream declares zero bit length"
    | BS.length payload /= expectedBytes =
        Left ("packed bitstream size mismatch: expected " ++ show expectedBytes ++ " bytes, got " ++ show (BS.length payload))
    | remBits /= 0 && (BS.index payload (expectedBytes - 1) .&. padMask) /= 0 =
        Left "packed bitstream has non-zero trailing padding bits"
    | otherwise = Right (unpack 0)
  where
    expectedBytes = (bitCount + 7) `div` 8
    remBits = bitCount `mod` 8
    padMask :: Word8
    padMask = (1 `shiftL` (8 - remBits)) - 1
    unpack !i
        | i >= bitCount = []
        | otherwise =
            let byte = BS.index payload (i `shiftR` 3)
                ch = if testBit byte (7 - (i .&. 7)) then '1' else '0'
             in ch : unpack (i + 1)

decodeInput :: FilePath -> BS.ByteString -> Either String (Basis, String)
decodeInput path raw
    | BS.length raw >= 4 && magic == magicBLC =
        Left "BLC bitstreams encode de Bruijn lambda terms, not binary combinator H-trees"
    | Just basis <- matchMagic = unpackBinary basis
    | otherwise = do
        bits <- parseAscii (BSC.unpack raw)
        Right (basisFromPath path, bits)
  where
    magic = BS.take 4 raw
    matchMagic
        | BS.length raw < 4 = Nothing
        | magic == magicIota = Just BasisIota
        | magic == magicRho = Just BasisRho
        | magic == magicKappa = Just BasisKappa
        | magic == magicZeta = Just BasisZeta
        | otherwise = Nothing

    unpackBinary basis
        | BS.length raw < 8 = Left "packed bitstream is shorter than 8-byte header"
        | w32 == 0 && basis == BasisIota && BS.length raw >= 12 =
            -- Accept legacy 12-byte uint64 IOTA header from scripts/emit-iota.sh.
            decodePayload (fromIntegral (readBE32 raw 8)) (BS.drop 12 raw) >>= \bits -> Right (basis, bits)
        | otherwise =
            decodePayload (fromIntegral w32) (BS.drop 8 raw) >>= \bits -> Right (basis, bits)
      where
        w32 = readBE32 raw 4

    parseAscii :: String -> Either String String
    parseAscii [] = Right []
    parseAscii (c : cs)
        | isSpace c = parseAscii cs
        | c == '0' || c == '*' = ('0' :) <$> parseAscii cs
        | c == '1' || c == 'i' || c == 'I' = ('1' :) <$> parseAscii cs
        | otherwise = Left ("invalid bit character in ASCII stream: " ++ show c)

parseTree :: String -> Either String Tree
parseTree [] = Left "empty bitstream"
parseTree bits = case go bits of
    Left err -> Left err
    Right (t, []) -> Right t
    Right (_, rest) -> Left ("trailing bits after complete tree: " ++ take 16 rest)
  where
    go [] = Left "unexpected end of bitstream"
    go ('1' : rest) = Right (Leaf, rest)
    go ('0' : rest) = do
        (fn, r1) <- go rest
        (arg, r2) <- go r1
        Right (App fn arg, r2)
    go (c : _) = Left ("unexpected bit: " ++ show c)

treeCounts :: Tree -> (Int, Int)
treeCounts = go 0 0
  where
    go !leaves !nodes Leaf = (leaves + 1, nodes + 1)
    go !leaves !nodes (App f a) =
        let (l1, n1) = go leaves (nodes + 1) f
         in go l1 n1 a

-- | Clockwise quarter-turn directions per depth mod 4 (fn = -dir, arg = +dir).
htreeDir :: Int -> (Double, Double)
htreeDir 0 = (1.0, 0.0)
htreeDir 1 = (0.0, 1.0)
htreeDir 2 = (-1.0, 0.0)
htreeDir _ = (0.0, -1.0)

-- | Compute exact H-tree bounding box anchored at root (0, 0).
computeBounds :: Double -> Tree -> Box
computeBounds l0 = go 0.0 0.0 0 (Box 0.0 0.0 0.0 0.0)
  where
    go !x !y !d (Box minX maxX minY maxY) node =
        let b1 = Box (min minX x) (max maxX x) (min minY y) (max maxY y)
         in case node of
                Leaf -> b1
                App fn arg ->
                    let !arm = l0 * (htreeShrink ** fromIntegral d)
                        (!dx, !dy) = htreeDir (d .&. 3)
                        b2 = go (x - dx * arm) (y - dy * arm) (d + 1) b1 fn
                     in go (x + dx * arm) (y + dy * arm) (d + 1) b2 arg

fmt :: Double -> String
fmt x = showFFloat (Just 3) x ""

fmtThin :: Double -> String
fmtThin x = showFFloat (Just 4) x ""

svgCircle :: Double -> Double -> Double -> String -> ShowS
svgCircle cx cy r fill =
    showString ("<circle cx=\"" ++ fmt cx ++ "\" cy=\"" ++ fmt cy ++ "\" r=\"" ++ fmtThin r ++ "\" fill=\"" ++ fill ++ "\"/>")

svgLine :: Double -> Double -> Double -> Double -> String -> Double -> Maybe Double -> ShowS
svgLine x1 y1 x2 y2 col sw mDash =
    let dash = maybe "" (\sc -> " stroke-dasharray=\"" ++ fmtThin (3.5 * sc) ++ " " ++ fmtThin (2.5 * sc) ++ "\"") mDash
     in showString
            ( "<line x1=\""
                ++ fmt x1
                ++ "\" y1=\""
                ++ fmt y1
                ++ "\" x2=\""
                ++ fmt x2
                ++ "\" y2=\""
                ++ fmt y2
                ++ "\" stroke=\""
                ++ col
                ++ "\" stroke-width=\""
                ++ fmtThin sw
                ++ "\" stroke-linecap=\"round\""
                ++ dash
                ++ "/>"
            )

renderSvg :: Basis -> Theme -> Double -> Tree -> String
renderSvg basis theme sizePx root =
    let (leaves, nodes) = treeCounts root
        l0 = 80.0 + 40.0 * logBase 2 (fromIntegral (nodes + 2))
        Box minX maxX minY maxY = computeBounds l0 root
        w = maxX - minX
        h = maxY - minY
        spanMax = max w h
        scaleFit = if spanMax <= 0.0 then 1.0 else (viewBoxSize - 2.0 * viewBoxPad) / spanMax
        tx x = (x - minX) * scaleFit + (viewBoxSize - w * scaleFit) / 2.0
        ty y = (y - minY) * scaleFit + (viewBoxSize - h * scaleFit) / 2.0
        pal = palette theme basis
        (edgesS, dotsS) = emit 0.0 0.0 0 root
        emit !x !y !d node =
            let !px = tx x
                !py = ty y
             in case node of
                    Leaf ->
                        let !parentArm = l0 * (htreeShrink ** fromIntegral (max 0 (d - 1)))
                            !sc = min 1.0 (parentArm / htreeMinArm)
                         in (id, svgCircle px py (2.0 * sc) (palAccent pal))
                    App fn arg ->
                        let !arm = l0 * (htreeShrink ** fromIntegral d)
                            !sc = min 1.0 (arm / htreeMinArm)
                            (!dx, !dy) = htreeDir (d .&. 3)
                            !fx = x - dx * arm
                            !fy = y - dy * arm
                            !ax = x + dx * arm
                            !ay = y + dy * arm
                            col = if even d then palInk pal else palAccent pal
                            !sw = 0.9 * sc
                            edgeFn = svgLine px py (tx fx) (ty fy) col sw Nothing
                            edgeArg = svgLine px py (tx ax) (ty ay) col sw (Just sc)
                            dotApp = svgCircle px py (0.9 * sc) (palDim pal)
                            (ef, df) = emit fx fy (d + 1) fn
                            (ea, da) = emit ax ay (d + 1) arg
                         in (edgeFn . edgeArg . ef . ea, dotApp . df . da)
        sizeStr = show (round sizePx :: Int)
        titleStr = basisLabel basis ++ " — " ++ show leaves ++ " leaves, " ++ show nodes ++ " nodes, " ++ show nodes ++ " bits"
        header =
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
                ++ "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\""
                ++ sizeStr
                ++ "\" height=\""
                ++ sizeStr
                ++ "\" viewBox=\"0 0 260 260\" preserveAspectRatio=\"xMidYMid meet\">\n"
                ++ "<title>"
                ++ titleStr
                ++ "</title>\n"
                ++ "<rect width=\"260\" height=\"260\" fill=\""
                ++ palBg pal
                ++ "\"/>\n"
     in (showString header . edgesS . dotsS . showString "\n</svg>\n") ""

main :: IO ()
main = do
    args <- getArgs
    if "-h" `elem` args || "--help" `elem` args
        then hPutStrLn stderr usage >> exitSuccess
        else pure ()
    opts <- either (\e -> dieMsg (e ++ "\n" ++ usage)) pure (parseArgs args)
    inPath <- maybe (dieMsg ("missing INPUT\n" ++ usage)) pure (optInput opts)
    raw <- if inPath == "-" then BS.getContents else BS.readFile inPath
    (basis, bits) <- either dieMsg pure (decodeInput inPath raw)
    tree <- either dieMsg pure (parseTree bits)
    let svg = renderSvg basis (optTheme opts) (optSize opts) tree
    case optOutput opts of
        Nothing -> hSetEncoding stdout utf8 >> hPutStr stdout svg
        Just outPath -> withFile outPath WriteMode $ \h -> hSetEncoding h utf8 >> hPutStr h svg
