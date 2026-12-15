#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
echo "Replay directory $out"
g++ -std=c++17 -O3 -Wall -Wextra direct/direct.cpp -o "$out/direct"
"$out/direct" > "$out/direct.txt"
grep -m 3 -E '^(N=|x\+y hits=|y-x hits=)' direct/direct.log | diff -u - "$out/direct.txt"
cat "$out/direct.txt"
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp exact/exact.cpp -o "$out/exact"
OMP_NUM_THREADS=${OMP_NUM_THREADS:-8} "$out/exact" > "$out/exact.txt"
grep -E '^(N=|pairs=|x\+y hits=|\|y-x\| hits=|mod 2\^64)' exact/exact.log | diff -u - "$out/exact.txt"
cat "$out/exact.txt"
echo 'Both checks reproduce the recorded results.'
