module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Scatter
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Unmarking and clutch level -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space uBranch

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

lemma peg_raise [CycleAPI k] {Y : Space k} (py : BProper Y.toPt)
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    {m : ℕ} (e : (l : ℕ∞) ≤ m) (y : pt k ⟶ Y) :
    raise e (peg t l x y) = peg t m x y := by
  -- d as in AmountRise (repeated to avoid touching that file)
  have b := (returnLeg.strong_orientLower w m (latSpace.F p k n 1 σ) (𝟙 _) e).rep
  have s := MarkerAPI.atlas_cart hx r e
  have eqn : lowerOver x le_rfl e ≫ project t l x ≫ returnLeg.base .. =
      project t m x ≫ returnLeg.base .. := by rw [← s.w_assoc,returnLeg.lower_base]
  have d : (deposit t l x).thenAs (returnLeg.orientLower _ _ _ e) (returnLeg.lower_base ..) =
      deposit t m x := by
    rw [deposit, deposit, Op.post_thenAs _ _ (homecoming r hx) vent.top b s _ _ eqn rfl]
    congr 1
    erw [returnSeed,returnSeed,← RiseLaw.orient r hx e,
      Op.thenAs_base _ _ (MarkerOrientationLaws.calibrated r hx).rep (b.base s)
        (squash _) (.id_horiz _) eqn, Op.base_id]
  let j := returnLeg.lower w (latSpace.F p k n 1 σ) (𝟙 _) e
  have t₀ := pin_square j y
  unfold raise peg
  erw [LinearMap.flip_apply, Op.thenAsₗ_apply,
    Op.post_thenAs _ _ (pinProper py y _) ((auxiliary py _).rep.comp vent.top)
      (b.base (prod.map_fst_pb j Y)) t₀.flip _ _ (returnLeg.lower_base ..) rfl,
    Op.base_base]
  erw [Op.base_id, bead, bead, ← Op.thenAsₗ_apply, map_smul,
    LinearMap.smul_apply, Op.thenAsₗ_apply, d]

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
