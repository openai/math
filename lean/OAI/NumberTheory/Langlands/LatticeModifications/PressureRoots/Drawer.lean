module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio

/-!
# Arithmetic envelopes: at mean, or at evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open ArithmeticIntersections Arith Duration EN

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type} (r : Station I l y) (A : Badges)
    [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G]
    (f : Festival B P R) (bank : Bank) (s : Span I)
    (e : I → (B.prime p).Eval)

/-- For a pressure result in the mean. -/
def globalDrawer : Drawer (r.poses A) (Vault f r A) where
  o _ := 0
  E := rectangle f r A (time r s.T)

local notation "test" => Lab.assay (studio S f p) r A bank s

lemma global_records :
    (globalDrawer r A f s).Records test (fun _ => .total) :=
  fun _ _ _ => mean_length ..

/-- For a pressure result at evaluations (possibly index dependent). -/
def evalDrawer :
    Drawer (r.poses A) (fun i => (e i).system.Pt (f.lift.row 1 (r.lab R ⊤ A i))) where
  o _ := 0
  E i x := (B.prime p).sections.rep (rectangle f r A (time r s.T) i x) (e i)

lemma eval_records [Complete B.R] :
    (evalDrawer r A f s e).Records test (fun i => .eval (e i)) := by
  intro b a i
  change Duration.length f r A (time r s.T) b a i (e i) = _
  rw [Duration.length, rep_offer]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

