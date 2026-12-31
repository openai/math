module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.FineryPD
public import OAI.NumberTheory.Langlands.AG.SheetsCard
import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedReel

/-! # Amount under refinement -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]
variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]
variable [MarkerProper p k n E] [Finite E] [Refinery p k n E]

variable [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E]
  [J.Valid p k n σ] [OpDetectAPI k] [FlatBasic k] [ChowModelAPI k] [AffineEtaleAPI k]

lemma amount_down {u : ℕ} {x : pt k ⟶ marked p k σ w}
    (r : MarkRange w a t l) (r' : MarkRange w a u l) (le : t ≤ u)
    (hx : marked.MapsBounded x a)
    (h : amount u l x = (J.levelIndex p k n σ u : ℚ) • (1 : A (pt k))) :
    amount t l x = (J.levelIndex p k n σ t : ℚ) • (1 : A (pt k)) := by
  let m := (J.congruence p k n σ u).relIndex (J.congruence p k n σ t)
  have hm : m * _ = _ := J.levelIndex_mul p k n σ le
  have mn : m ≠ 0 := left_ne_zero_of_mul (hm.symm ▸ J.levelIndex_ne p k n σ u)
  have e : (t : ℕ∞) ≤ u := Nat.cast_le.mpr le
  let i := lowerOver x e (le_refl (l : ℕ∞))
  have s : Polish i := Refinery.lower hx r' r e
  obtain ⟨bf,pi⟩ := sheets_maps s.finite s.etale
  have z : sheets i = (m : ℚ) • Op.unit _ := by
    refine sub_eq_zero.mp (OpDetectAPI.zero ((Op.graded _ _).sub_mem (sheets_degree bf)
      ((Op.graded _ _).smul_mem _ (Op.unit_degree _))) ?_)
    intro y
    rw [map_sub, map_smul, sheets_pull s.finite s.etale y m (refine_card r r' e hx _) mn,
        show Op.unit _ = 1 from rfl,map_one, sub_self]
  have pf := homecoming r hx
  have low : (portion u l x).post i s.project = (m : ℚ) • portion t l x := by
    erw [portion, ← polish_pd r hx r' hx (.id _) s,
      ← Op.thenAs_post _ _ pf.rep pi (.id _) (Category.comp_id _) (Category.id_comp _)]
    rw [← sheets, z, ← Op.thenAsₗ_apply,map_smul,Op.thenAsₗ_apply,Op.thenAs_unit _ pf.rep]
    rfl
  have eq : crust u l x = (m : ℚ) • crust t l x := by
    rw [crust,crust, ← Op.postₗ_apply (portion t l x), ← map_smul, ← low, Op.postₗ_apply,
      Op.post_post _ pi pf (.id _) _ _ ((Category.comp_id _).trans s.project)]
    simp only [s.project]
  apply smul_right_injective _ (show (m : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr mn)
  beta_reduce
  rw [smul_smul, ← Nat.cast_mul, hm, ← h, amount, amount, ← then_crust r hx,
    ← then_crust r' hx, eq, ← Op.thenAsₗ_apply (β := (m : ℚ) • _), map_smul,map_smul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
