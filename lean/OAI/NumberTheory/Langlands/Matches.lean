module

public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Finite-level criterion matching an embedding to an evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Local embedding given by a sector at some finite stage of the tower. -/
def PlaceTower.through (T : PlaceTower) {F : GField} {n : ℕ} (h : F ≤ T.K n)
    {p : Nat.Primes} (v : AbovePrime (T.K n) p) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp
    ((T.emb p n v).toRingHom.comp (GField.incl h))

/-- The embedding matches the evaluation's path, certified by a finite
stage. -/
def Base.Matches (B : Base) (T : PlaceTower) {p : Nat.Primes} (e : (B.prime p).Eval)
    {F : GField} (ι : F →+* Cp p) : Prop :=
  ∃ (n : ℕ) (h : F ≤ T.K n) (v : AbovePrime (T.K n) p),
    e.Picks (B.place (T.K n) (.finite v)) ∧ ι = T.through h v

end OAI.NumberTheory.Langlands
