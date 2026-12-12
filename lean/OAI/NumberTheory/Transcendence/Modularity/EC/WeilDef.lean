module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Hom

/-!
# Pairing convention

We use the commutator formula for the Weil pairing. The definition is
totalized (we use it only for points of order dividing n prime to the characteristic).
Sign convention gives the positive exponential for (1,τ) in analytic uniformization.
-/

@[expose] public section
noncomputable section
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {K : Type} [Field K] (E : EC K)

open Classical in
/-- Function of z (away from finitely many points) of divisor [P] + [Q] - [P+Q] - [O]. -/
def chordQuot (P Q z : E.Pt) : K :=
  if P = 0 ∨ Q = 0 then 1
  else if P + Q = 0 then z.x - P.x
  else (z.y - P.y - E.toAffine.slope P.x Q.x P.y Q.y * (z.x - P.x)) /
    (z.x - (P+Q).x)

/-- For n-torsion P, a function of divisor n[-P] - n[O]. -/
def weilFn (n : ℕ) (P z : E.Pt) : K :=
  ∏ i ∈ Finset.range n, E.chordQuot (-P) (i • -P) z

def commutator (n : ℕ) (P Q z : E.Pt) : K :=
  (E.weilFn n P z * E.weilFn n Q (z+P)) /
    (E.weilFn n Q z * E.weilFn n P (z+Q))


def IsWeil (n : ℕ) (P Q : E.Pt) (c : Kˣ) : Prop :=
  ∀ {L : Type} [Field L] [IsAlgClosed L] (i : K →+* L),
    ∀ᶠ z in cofinite, (E.map i).commutator n (P.map i) (Q.map i) z = i c

open Classical in
/-- The Weil pairing (on n-torsion). -/
def weil (n : ℕ) (P Q : E.Pt) : Kˣ :=
  if h : ∃ c, E.IsWeil n P Q c then h.choose else 1

end OAI.NumberTheory.Transcendence.Modularity.EC
