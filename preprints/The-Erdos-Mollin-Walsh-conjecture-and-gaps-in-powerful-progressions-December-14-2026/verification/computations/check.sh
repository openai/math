#!/bin/sh
# Check the tables, prime certificates, partitions and numerical bounds.
# The full enumeration commands are in README.md.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys
if sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later for these checks.")'
cd verify
python3 verify_table.py
python3 progression_constants.py
python3 log_check.py
cd ../step2
python3 verify.py
echo 'All checks of the recorded data and numerical bounds passed.'
