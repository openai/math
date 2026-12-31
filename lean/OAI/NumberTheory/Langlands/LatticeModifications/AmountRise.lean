module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Amount and clutch level -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]
variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]

variable [MarkerAPI p k n E] [MarkerProper p k n E] [RiseLaw p k n E]
  [DropHomotopy p k n E]
  {x : pt k ⟶ marked p k σ w}

lemma amount_rise (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    {m : ℕ} (e : (l : ℕ∞) ≤ m) :
    amount t m x = amount t l x := by
  have b := (returnLeg.strong_orientLower w m (latSpace.F p k n 1 σ) (𝟙 _) e).rep
  have s := MarkerAPI.atlas_cart hx r e
  have w : lowerOver x le_rfl e ≫ project t l x ≫ returnLeg.base .. =
      project t m x ≫ returnLeg.base .. := by rw [← s.w_assoc,returnLeg.lower_base]
  have d : (deposit t l x).thenAs (returnLeg.orientLower _ _ _ e) (returnLeg.lower_base ..) =
      deposit t m x := by
    rw [deposit, deposit, Op.post_thenAs _ _ (homecoming r hx) vent.top b s _ _ w rfl]
    congr 1
    erw [returnSeed,returnSeed,← RiseLaw.orient r hx e,
      Op.thenAs_base _ _ (MarkerOrientationLaws.calibrated r hx).rep (b.base s)
        (squash _) (.id_horiz _) w, Op.base_id]
  unfold amount
  rw [← d]
  exact vent.mass_then vent b (returnLeg.lower_drop ..) _ (returnLeg.orientDrop_comp ..) _

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
