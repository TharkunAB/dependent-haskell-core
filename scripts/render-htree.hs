#!/usr/bin/env -S runhaskell -package-env=-
{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Wall -Werror=incomplete-patterns #-}

{- | Independent H-tree SVG renderer for single-combinator bitstreams
(@.iota@, @.rho@, @.kappa@, @.zeta@).

Uses only GHC boot packages (@base@ and @bytestring@) with zero repository
source imports. Reads self-evaluating identity-framed binary bitstreams
(@I_basis payload@: @0011@ for @ι@, @00010111@ for @κ@, @001010011011@ for
@ρ@, @00100100110111@ for @ζ@, MSB-first zero-padded), legacy 12-byte @"IOTA"@
binary streams, and plain ASCII prefix bitstreams (@'0'@/@'1'@ or Barker
@'*'@/@'i'@). By default strips the outer @I_basis@ framing marker before
rendering; pass @--keep-marker@ to render the full self-evaluating tree.

Usage:
  @runhaskell -package-env=- scripts/render-htree.hs INPUT.{iota,rho,kappa,zeta} [-o OUT.svg] [--size 800] [--theme light|dark] [--keep-marker]@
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
    , optKeepMarker :: !Bool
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
usage = "usage: runhaskell -package-env=- scripts/render-htree.hs INPUT.{iota,rho,kappa,zeta} [-o OUT.svg] [--size 800] [--theme light|dark] [--keep-marker]"

dieMsg :: String -> IO a
dieMsg msg = hPutStrLn stderr ("render-htree: " ++ msg) >> exitFailure

parseArgs :: [String] -> Either String Opts
parseArgs = go (Opts Nothing Nothing 800.0 ThemeLight False)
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
    go o ("--keep-marker" : rest) = go o{optKeepMarker = True} rest
    go o (arg : rest)
        | Just s <- stripPrefix "--size=" arg = go o ("--size" : s : rest)
        | Just t <- stripPrefix "--theme=" arg = go o ("--theme" : t : rest)
        | arg /= "-" && "-" `isSuffixOf` take 1 arg = Left ("unknown option: " ++ arg)
        | Nothing <- optInput o = go o{optInput = Just arg} rest
        | otherwise = Left ("unexpected extra argument: " ++ arg)

-- | Self-evaluating identity prefixes (pairwise prefix-free).
idPrefixIota, idPrefixKappa, idPrefixRho, idPrefixZeta, idPrefixBLC :: String
idPrefixIota = "0011"
idPrefixKappa = "00010111"
idPrefixRho = "001010011011"
idPrefixZeta = "00100100110111"
idPrefixBLC = "010010"

legacyMagicIota, legacyMagicBLC :: BS.ByteString
legacyMagicIota = BS.pack [73, 79, 84, 65] -- "IOTA"
legacyMagicBLC = BS.pack [66, 76, 67, 0] -- "BLC\0"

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

unpackAllBits :: BS.ByteString -> String
unpackAllBits payload = go 0
  where
    total = BS.length payload * 8
    go !i
        | i >= total = []
        | otherwise =
            let byte = BS.index payload (i `shiftR` 3)
                ch = if testBit byte (7 - (i .&. 7)) then '1' else '0'
             in ch : go (i + 1)

scanPrefixTree :: String -> Either String (String, String)
scanPrefixTree = go (1 :: Int) []
  where
    go 0 acc rest = Right (reverse acc, rest)
    go _ _ [] = Left "truncated binary combinator tree"
    go !need acc ('0' : rest) = go (need + 1) ('0' : acc) rest
    go !need acc ('1' : rest) = go (need - 1) ('1' : acc) rest
    go _ _ (c : _) = Left ("unexpected bit: " ++ show c)

scanBLCTerm :: String -> Either String (String, String)
scanBLCTerm = go (1 :: Int) []
  where
    go 0 acc rest = Right (reverse acc, rest)
    go _ _ [] = Left "truncated BLC bit stream"
    go !need acc ('0' : '0' : rest) = go need ('0' : '0' : acc) rest
    go !need acc ('0' : '1' : rest) = go (need + 1) ('1' : '0' : acc) rest
    go _ _ ('0' : []) = Left "truncated BLC constructor tag"
    go !need acc ('1' : rest) = scanVar (need - 1) ('1' : acc) rest
    go _ _ (c : _) = Left ("unexpected bit: " ++ show c)

    scanVar !need acc ('1' : rest) = scanVar need ('1' : acc) rest
    scanVar !need acc ('0' : rest) = go need ('0' : acc) rest
    scanVar _ _ [] = Left "unterminated BLC variable"
    scanVar _ _ (c : _) = Left ("unexpected bit: " ++ show c)

isAsciiBitByte :: Word8 -> Bool
isAsciiBitByte w =
    w == 48 -- '0'
        || w == 49 -- '1'
        || w == 42 -- '*'
        || w == 105 -- 'i'
        || w == 73 -- 'I'
        || w == 32 -- ' '
        || w == 9 -- '\t'
        || w == 10 -- '\n'
        || w == 13 -- '\r'

decodeLegacyIota12 :: BS.ByteString -> Either String (Basis, String)
decodeLegacyIota12 raw =
    let bitCount = fromIntegral (readBE32 raw 8) :: Int
        expectedBytes = (bitCount + 7) `div` 8
        payload = BS.drop 12 raw
        remBits = bitCount `mod` 8
        padMask :: Word8
        padMask = (1 `shiftL` (8 - remBits)) - 1
     in if bitCount <= 0
            then Left "legacy IOTA bitstream declares zero bit length"
            else
                if BS.length payload /= expectedBytes
                    then Left "legacy IOTA bitstream payload size mismatch"
                    else
                        if remBits /= 0 && (BS.index payload (expectedBytes - 1) .&. padMask) /= 0
                            then Left "legacy IOTA bitstream has non-zero trailing padding bits"
                            else Right (BasisIota, take bitCount (unpackAllBits payload))

decodeInput :: Bool -> FilePath -> BS.ByteString -> Either String (Basis, String)
decodeInput keepMarker path raw
    | BS.null raw = Left "empty bitstream"
    | BS.length raw >= 4 && BS.take 4 raw == legacyMagicBLC =
        Left blcErr
    | Just blcRest <- stripPrefix idPrefixBLC allBits
    , Right (_, pad) <- scanBLCTerm blcRest
    , length pad < 8 && all (== '0') pad =
        Left blcErr
    | Right ok <- decodeIdentityFramed = Right ok
    | BS.length raw >= 12 && BS.take 4 raw == legacyMagicIota && readBE32 raw 4 == 0 =
        decodeLegacyIota12 raw
    | BS.all isAsciiBitByte raw = do
        bits <- parseAscii (BSC.unpack raw)
        Right (basisFromPath path, bits)
    | otherwise = decodeIdentityFramed
  where
    blcErr = "BLC bitstreams encode de Bruijn lambda terms, not binary combinator H-trees"
    allBits = unpackAllBits raw

    decodeIdentityFramed = do
        (basis, prefix, afterPrefix) <- matchPrefix allBits
        (payload, pad) <- scanPrefixTree afterPrefix
        if length pad >= 8
            then Left "packed bitstream has unexpected trailing bytes"
            else
                if any (/= '0') pad
                    then Left "packed bitstream has non-zero trailing padding bits"
                    else Right (basis, if keepMarker then prefix ++ payload else payload)

    matchPrefix bits
        | Just rest <- stripPrefix idPrefixIota bits = Right (BasisIota, idPrefixIota, rest)
        | Just rest <- stripPrefix idPrefixKappa bits = Right (BasisKappa, idPrefixKappa, rest)
        | Just rest <- stripPrefix idPrefixRho bits = Right (BasisRho, idPrefixRho, rest)
        | Just rest <- stripPrefix idPrefixZeta bits = Right (BasisZeta, idPrefixZeta, rest)
        | otherwise = Left "unrecognized binary bitstream prefix (expected identity-framed .iota/.kappa/.rho/.zeta or ASCII bits)"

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
    (basis, bits) <- either dieMsg pure (decodeInput (optKeepMarker opts) inPath raw)
    tree <- either dieMsg pure (parseTree bits)
    let svg = renderSvg basis (optTheme opts) (optSize opts) tree
    case optOutput opts of
        Nothing -> hSetEncoding stdout utf8 >> hPutStr stdout svg
        Just outPath -> withFile outPath WriteMode $ \h -> hSetEncoding h utf8 >> hPutStr h svg
