#!/bin/sh
# Reproduce the full enumerations with fresh job directories.
set -eu
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS
sh check.sh
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
echo "$work"
cp -R verify "$work/"
mkdir "$work/step2"
cp step2/step2.cpp step2/run.py step2/verify.py step2/pairs.json step2/small.py "$work/step2/"
chmod -R u+w "$work/verify" "$work/step2"
{
  python3 -V
  g++ --version
  clang++ --version
  sha256sum verify/check.cpp step2/step2.cpp
} > "$work/environment.txt"
(
  cd "$work/verify"
  python3 gcc_run.py > gcc.log
  python3 clang_run.py > clang.log
  python3 run.py 16 > paired.log
  python3 verify_table.py
  python3 log_check.py
  python3 direct_check.py > direct-check.log
)
cmp "$work/verify/pairs-raw.txt" verify/pairs-raw.txt
(
  cd "$work/step2"
  python3 run.py 16 > jobs.log
  python3 verify.py
  python3 small.py > small.log
)
cmp "$work/step2/hits.txt" step2/hits.txt
diff -qr "$work/step2/logs" step2/logs
cmp "$work/verify/record.cpp" verify/record.cpp
cmp "$work/verify/direct-check.log" verify/direct-check.log
cmp "$work/step2/small.log" step2/small.log
echo "Both searches and the direct comparisons reproduced the recorded outputs."
