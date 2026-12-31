set -ex
export PYTHONHASHSEED=0
rustc --edition=2021 -O -C overflow-checks=yes solver.rs
python3 sixfold.py
python3 pre.py
python3 score.py >book
python3 lady.py
rustc --edition=2021 -O -C overflow-checks=yes bandtest.rs
./bandtest
python3 unit.py
python3 ribbon.py
echo OK
