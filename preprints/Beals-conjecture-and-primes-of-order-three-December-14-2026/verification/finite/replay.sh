#!/bin/sh
# Replay one or both checks. Outputs go into a fresh directory.
set -eu
cd "$(dirname "$0")"
part=${1:-all}
compiler=${2:-gcc}
case "$part" in
  powers|cubes|all) ;;
  *) echo 'Use powers, cubes or all' >&2; exit 2 ;;
esac
case "$compiler" in
  gcc) cxx=g++; flags=-fopenmp ;;
  clang) cxx=clang++; flags='-fsanitize=undefined -fsanitize-trap=undefined' ;;
  *) echo 'Use gcc or clang' >&2; exit 2 ;;
esac
out=$(mktemp -d ./replay.XXXXXXXX)
echo "Replay directory $out"
"$cxx" --version | head -1
python3 --version
if [ "$part" != cubes ]; then
  "$cxx" -std=c++17 -O3 -Wall -Wextra $flags check.cpp -o "$out/check"
  "$out/check" 74 > "$out/powers.log"
  cmp "$compiler-74.log" "$out/powers.log"
  python3 crosscheck.py "$out/check" "$out/powers.log" > "$out/crosscheck.log"
  cmp crosscheck.log "$out/crosscheck.log"
  echo 'Power sum search and small direct checks agree with the recorded logs.'
fi
if [ "$part" != powers ]; then
  if [ "$compiler" = gcc ]; then flags=''; fi
  "$cxx" -std=c++17 -O3 -Wall -Wextra $flags cubes.cpp -o "$out/cubes"
  "$out/cubes" 112 > "$out/cubes.log"
  cmp "cubes-$compiler-112.log" "$out/cubes.log"
  python3 cubes_crosscheck.py "$out/cubes" "$out/cubes.log" > "$out/cubes-crosscheck.log"
  cmp cubes-crosscheck.log "$out/cubes-crosscheck.log"
  echo 'Two-cube search and direct cube checks agree with the recorded logs.'
fi
