#!/bin/bash
# tests/tamper.sh — six planted defects for PaperSnevily.
# Each defect is applied to a copy, the module is typechecked, and the mutant MUST be rejected.
# On success prints:  ALL 6 TAMPERING TESTS REJECTED
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
mkdir -p checks/evidence
LOG=checks/evidence/tamper_last.log
: > "$LOG"
log() { printf '%s\n' "$*" >> "$LOG"; }
FAILED=0

mutate() { # file, python-expression that edits text s -> new
  local f="$1" expr="$2"
  cp "$f" "$f.bak"
  python3 - "$f" "$expr" <<'PY'
import sys
f, expr = sys.argv[1], sys.argv[2]
s = open(f).read()
t = eval(expr, {}, {"s": s})
assert t != s, "mutation did not change the file"
open(f, "w").write(t)
PY
  if [ $? -ne 0 ]; then log "MUTATION-FAILED-TO-APPLY $f"; FAILED=1; cp "$f.bak" "$f"; rm -f "$f.bak"; return 1; fi
}

check() { # name, file, expr
  local name="$1" f="$2" expr="$3"
  mutate "$f" "$expr" || return
  out=$(lake env lean "$f" 2>&1); rc=$?
  if [ "$rc" -eq 0 ]; then
    log "NOT OK $name survived"; log "$(printf '%s\n' "$out" | tail -15)"
    echo "NOT OK $name survived"; FAILED=1
  else
    log "ok $name rejected (exit $rc)"; log "$(printf '%s\n' "$out" | tail -6)"
    echo "ok $name rejected"
  fi
  cp "$f.bak" "$f"; rm -f "$f.bak"
}

S=Snevily/SnevilySubsquare.lean
B=Snevily/Bridge.lean

# 1. quadrangle: weaken the conclusion (l₂ -> j₁ on the right).
check "quadrangle conclusion" "$S" \
  "s.replace(': a k₁ * b l₁ = a k₂ * b l₂ := by', ': a k₁ * b l₁ = a k₂ * b j₁ := by', 1)"

# 2. no_intercalate: change the conclusion b₁ = b₂ to b₁ = a₁.
check "no_intercalate conclusion" "$S" \
  "s.replace(': b₁ = b₂ := by', ': b₁ = a₁ := by', 1)"

# 3. hasTransversal_card_three: negate the conclusion.
check "card_three conclusion" "$S" \
  "s.replace('(hB : #B = 3) :\n    HasTransversal A B := by', '(hB : #B = 3) :\n    ¬ HasTransversal A B := by', 1)"

# 4. hasTransversal_of_small: break the equal-cardinality hypothesis.
check "of_small hypothesis" "$S" \
  "s.replace('(hAB : #A = #B)', '(hAB : #A = #B + 1)', 1)"

# 5. prod_univ_eq_one_of_sq: weaken the order hypothesis from 4 to 2.
check "prod_univ hypothesis" "$S" \
  "s.replace('(h4 : 4 ≤ Fintype.card H)', '(h4 : 2 ≤ Fintype.card H)', 1)"

# 6. bridge: weaken the iff to one direction.
check "bridge direction" "$B" \
  "s.replace('HasTransversal A B ↔ HasTransversalBij A B := by', 'HasTransversal A B → HasTransversalBij A B := by', 1)"

if [ "$FAILED" -eq 0 ]; then
  echo "ALL 6 TAMPERING TESTS REJECTED"
else
  echo "TAMPERING TESTS FAILED"; exit 1
fi
