module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Defs
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Passing to a Tate twist
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open ArithmeticGeometry.Langlands

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable {i : G →* Gp p} (Y : FRep E G)

local notation "k" => ℚ_[p]

section
variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]
    {σ : Representation ℚ_[p] G A} {t : A}

private lemma transfer (h : PeriodAction σ)
    (ht : ∀ g, σ g t = cycloQ k p (i g) • t)
    (m : ℕ) (g : G) (x : PT k E Y.dual A) :
    (twist i Y m).dual.diag σ g (PT.rmul k E Y.dual (t ^ m) x) =
      PT.rmul k E Y.dual (t ^ m) (Y.dual.diag σ g x) := by
  let c := ((cycloQ k p).toMonoidHom.comp i) ^ m
  let χ := (algebraMap k E).toMonoidHom.comp c
  have key (v : Dual E Y) :
      χ g • (twist i Y m).dual.ρ g v = Y.dual.ρ g v := by
    refine LinearMap.ext fun y => ?_
    change χ g • v (χ g⁻¹ • Y.ρ g⁻¹ y) = _
    rw [map_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]; rfl
  have he : σ g (t ^ m) = c g • (t ^ m) := by
    change (h.alg g) _ = _
    rw [map_pow, PeriodAction.alg_apply, ht, smul_pow, MonoidHom.pow_apply]; rfl
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul v a =>
    rw [PT.rmul_tmul, FRep.diag_tmul, FRep.diag_tmul, PT.rmul_tmul,
        h.mul, he, smul_mul_assoc, ← key, map_smul, map_smul, LinearMap.smul_apply]
    exact (algebraMap_smul E _ _).symm

end

variable [PeriodRings] [PeriodRingFacts]

lemma twists (hi : IsOpen (Set.range i)) (hy : Y.DRAdmissible i) (m : ℕ) :
    (twist i Y m).DRAdmissible i := by
  suffices h : (twist i Y m).dual.DRAdmissible i from
    (h.dual hi).iso (FRep.dual_dual _)
  let D₁ := Y.dual.DdR i
  let D₂ := (twist i Y m).dual.DdR i
  have h : Submodule.span (E ⊗[k] BdR p) (D₁ : Set (PT k E Y.dual (BdR p))) = ⊤ := hy.dual hi
  change Submodule.span _ (D₂ : Set (PT k E Y.dual (BdR p))) = ⊤
  rw [← top_le_iff, ← h, Submodule.span_le]
  intro x hx
  let y := PT.rmul k E Y.dual (BdR.t p ^ m) x
  have hy : y ∈ D₂ := fun g => by
    unfold y
    rw [transfer Y (BdR.action i) (fun _ => BdR.smul_t _), hx g]
  have : x = ((1 : E) ⊗ₜ[k] (BdR.t p ^ m)⁻¹) • y := by
    unfold y
    rw [PT.one_tmul_smul, ← LinearMap.comp_apply, ← PT.rmul_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (BdR.t_ne_zero p)), PT.rmul_one]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

lemma from_twist (m : ℕ) (x : (twist i Y m).dual.DCris i) :
    ∃ y : Y.dual.DCris i, PT.rmul k E Y.dual (BCris.t p ^ m) y.val = x.val := by
  have ht := (BCris.isUnit_t p).pow m
  obtain ⟨u, hu⟩ := ht.exists_right_inv
  let y := PT.rmul k E Y.dual u x.val
  have e : PT.rmul k E Y.dual (BCris.t p ^ m) y = x.val := by
    unfold y
    rw [← LinearMap.comp_apply, ← PT.rmul_mul, hu, PT.rmul_one]; rfl
  refine ⟨⟨y, fun g => PT.rmul_injective ht.ne_zero ?_⟩, e⟩
  rw [← transfer Y (BCris.action i) (fun _ => BCris.smul_t _), e, x.prop g]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
