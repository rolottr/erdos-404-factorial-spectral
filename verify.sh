#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

check_sha256sums() {
  echo "=== [1/6] Checking SHA256SUMS ==="
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
}

check_digest() {
  local label="$1"
  local file="$2"
  local expected="$3"
  local actual
  actual="$(sha256_of "$file")"
  if [[ "$actual" != "$expected" ]]; then
    echo "ERROR: $label digest mismatch: expected $expected, got $actual" >&2
    exit 1
  fi
  echo "OK: $label SHA-256 = $actual"
}

check_sha256sums

echo "=== [2/6] Spectral Gate-0 verifier + 12 planted faults + C crosscheck ==="
python3 spectral/verify_404_r2.py > "$TMPDIR/spectral.out"
cat "$TMPDIR/spectral.out"
check_digest "spectral/verify_404_r2.py stdout" "$TMPDIR/spectral.out" \
  "b875d4701fd6ecc7bcc952d4fd1bb3087c4b3d834d354b1cdcecd2ca9a450a5a"

set +e
python3 spectral/verify_404_r2.py --self-test > "$TMPDIR/spectral.st" 2>&1
st_code=$?
set -e
if [[ "$st_code" -ne 10 ]]; then
  echo "ERROR: spectral --self-test expected exit 10, got $st_code" >&2
  cat "$TMPDIR/spectral.st" >&2
  exit 1
fi
viol_count="$(grep -c '^VIOLATION:' "$TMPDIR/spectral.st")"
if [[ "$viol_count" -ne 12 ]]; then
  echo "ERROR: spectral --self-test expected 12 VIOLATION lines, got $viol_count" >&2
  exit 1
fi
python3 spectral/verify_404_r2.py --self-test control > "$TMPDIR/spectral.ctrl"
grep -q '^CONTROL_OK$' "$TMPDIR/spectral.ctrl"
echo "OK: spectral self-test (12/12 planted faults caught, control OK)"

cc -std=c11 -O2 -Wall -Wextra spectral/replay.c -o "$TMPDIR/replay_spectral"
python3 spectral/verify_404_r2.py --records > "$TMPDIR/py_spectral.rec"
"$TMPDIR/replay_spectral" < spectral/masks.txt > "$TMPDIR/c_spectral.rec"
cmp "$TMPDIR/py_spectral.rec" "$TMPDIR/c_spectral.rec"
check_digest "spectral C/Python 24,592 records" "$TMPDIR/py_spectral.rec" \
  "1f2d008094528459a7dbeb539145c5ed3848161aafa2b842da914d7cd0e53c4e"

echo "=== [3/6] Lifts (h=9,10) Gate-0 verifier + 11 planted faults + C++ crosscheck ==="
python3 lifts/verify_404_r2_lifts.py > "$TMPDIR/lifts.out"
cat "$TMPDIR/lifts.out"
check_digest "lifts/verify_404_r2_lifts.py stdout" "$TMPDIR/lifts.out" \
  "69975959461499ddac2c0d961f3bed65b88bc3f01e600d016bcb965c050c6172"

python3 lifts/verify_404_r2_lifts.py --self-test > "$TMPDIR/lifts.st"
viol_count="$(grep -c '^10 VIOLATION:' "$TMPDIR/lifts.st")"
if [[ "$viol_count" -ne 11 ]]; then
  echo "ERROR: lifts --self-test expected 11 VIOLATION lines, got $viol_count" >&2
  exit 1
fi
grep -q '^0 CONTROL_OK$' "$TMPDIR/lifts.st"
echo "OK: lifts self-test (11/11 planted faults caught, control OK)"

g++ -std=c++17 -O3 -Wall -Wextra lifts/replay.cpp -o "$TMPDIR/replay_lifts"
(
  cd lifts
  python3 verify_404_r2_lifts.py --records > "$TMPDIR/py_lifts.rec"
  "$TMPDIR/replay_lifts" > "$TMPDIR/cpp_lifts.rec"
)
cmp "$TMPDIR/py_lifts.rec" "$TMPDIR/cpp_lifts.rec"
check_digest "lifts C++/Python 94,597 records" "$TMPDIR/py_lifts.rec" \
  "39eddf203b8e0695cbc59bcfd5f364449c0364285875d5300018462850e94d3f"

echo "=== [4/6] Windows (h=5..8) Gate-0 verifier + 9 planted faults + C++ crosscheck ==="
python3 windows_h5_h8/verify_404_c.py > "$TMPDIR/windows.out"
cat "$TMPDIR/windows.out"
check_digest "windows_h5_h8/verify_404_c.py stdout" "$TMPDIR/windows.out" \
  "231ab2b75e75e230f7dcddbe919e456d472c9c8d03ba680a65ec09f8d88a7b6d"

python3 windows_h5_h8/verify_404_c.py --self-test > "$TMPDIR/windows.st"
viol_count="$(grep -c '^10 VIOLATION:' "$TMPDIR/windows.st")"
if [[ "$viol_count" -ne 9 ]]; then
  echo "ERROR: windows --self-test expected 9 VIOLATION lines, got $viol_count" >&2
  exit 1
fi
grep -q '^0 CONTROL_OK$' "$TMPDIR/windows.st"
echo "OK: windows self-test (9/9 planted faults caught, control OK)"

g++ -std=c++17 -O3 -Wall -Wextra windows_h5_h8/replay.cpp -o "$TMPDIR/replay_windows"
(
  cd windows_h5_h8
  python3 verify_404_c.py --records > "$TMPDIR/py_windows.rec"
  "$TMPDIR/replay_windows" > "$TMPDIR/cpp_windows.rec"
)
cmp "$TMPDIR/py_windows.rec" "$TMPDIR/cpp_windows.rec"
check_digest "windows C++/Python 13 records" "$TMPDIR/py_windows.rec" \
  "eeee2cdb509167f91e09d3540b2c7b25ecf46f20e8b1141421a64ab524e4a9ea"

echo "=== [5/6] Independent C byte-array DP cover recomputation ==="
cc -std=c11 -O2 -Wall -Wextra -Werror independent_checks/ref_r2_covers.c -o "$TMPDIR/ref_r2_covers"
"$TMPDIR/ref_r2_covers" | tee "$TMPDIR/covers.out"
grep -q '^RESULT AGREE$' "$TMPDIR/covers.out"

echo "=== [6/6] Independent C quiet-row & small-prime interpolation probes ==="
cc -std=c11 -O2 -Wall -Wextra -Werror independent_checks/ref_r2_probe.c -o "$TMPDIR/ref_r2_probe"
"$TMPDIR/ref_r2_probe" | tee "$TMPDIR/probe.out"
grep -q 'ok(>=1/12)=1' "$TMPDIR/probe.out"
[[ "$(grep -c 'ok=1$' "$TMPDIR/probe.out")" -eq 4 ]]

echo "ALL CHECKS PASSED."
