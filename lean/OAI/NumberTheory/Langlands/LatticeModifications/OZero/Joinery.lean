module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Recipe
public import OAI.NumberTheory.Langlands.WeaveSG

/-!
# FD assembly under any word split

In the arithmetic system before pricing or deployment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Duration

section
variable {ι : Type} [DecidableEq ι] {K : LabelKit}
  {C : Ac.{0}} [Tensor C] [Rows C]
  (J : SGFun K.groupoid (Row.core C)) (κ : ι → Lab K)

/-- Row isomorphism for a split. -/
def joinery {u v w : Finset ι} (h : CatWords u v w) :
    (J.row (stack κ u) * J.row (stack κ v)).Iso (J.row (stack κ w)) :=
  (J.mulIso ..).trans (J.iso (stack.merge κ h))

variable {κ} (S : LMS C)

def lumber : SGMaterial (G := Row.core C) (fun A => S A) where
  act := S.act
  unit := 0
  mul := S.mul
  act_id := S.act_refl
  act_seq := S.act_trans
  act_prod := S.act_mul
  act_assoc := S.act_mulAssoc
  act_swap := S.act_mulComm
  act_unit := S.act_mulOne

variable {S} (x : ∀ i, S (J.row (κ i)))

lemma fold_eq {w : Finset ι} (t : Duration.Tree w) :
    fold J x t = ((lumber S).pull J).tuck x w := by
  induction t with
  | nil =>
    rw [fold, Weaver.tuck_empty]
    exact ((congrArg _ (S.act_zero J.unitIso)).trans
      (S.act_zero (J.iso (stack.unit κ)))).symm
  | single i => rw [fold, Weaver.tuck_single]; rfl
  | cat h _ _ i j =>
    rw [fold, i, j]
    exact ((lumber S).pull J).tuck_merge x h

lemma batch_join {u v w : Finset ι} (h : CatWords u v w) :
    S.act (joinery J κ h) (S.mul (batch J x u) (batch J x v)) =
      batch J x w := by
  rw [joinery, S.act_trans, batch, batch, batch, fold_eq, fold_eq, fold_eq]
  exact ((lumber S).pull J).tuck_merge x h
end

open Supply ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  (S : FieldSetup F) {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
variable (f : Festival B T R)
variable {u v w : Sigils} (h : CatWords u v w)

abbrev truss :=
  joinery (reg f)
    (S.chassis.brocade R Badge.chip (fun j => zoomMicro j.2) ⊤) h

lemma truss_stack [NeutralTensor B.R] :
    (truss S f h).hom =
      B.R.nIncl.map (f.lift.rep.stackMul
        (S.chassis.brocade R Badge.chip (fun j => zoomMicro j.2) ⊤) h).hom :=
  rfl

variable {S}

/-- Anytime arithmetic plate (FD assembly) for **any split**. -/
lemma plate_join (t : Terrain l y) (P : t.venue.Pose Z) (d : Badge → ℝ) :
    (B.prime p).system.act (truss S f h)
      ((B.prime p).system.mul (plate f t u P d) (plate f t v P d)) =
      plate f t w P d :=
  batch_join _ _ h

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
