module

public import OAI.NumberTheory.Langlands.LocalRecipe.Cat
public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.TailTensorBasic

import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tail product descends to local limits

Following Paper 1 (calculus:localmodel). We use just two consequences
of profile multiplication:

* Mean length grows by at most a bounded factor when tensoring by
  something moderate (more precisely, having bounded initial profiles).
* Tensoring preserves the length inequality from a monomorphism.

Together with right exactness this suffices to check preservation of
weak isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

section

variable {C D : Ac} [Abel C] [Abel D] [Measured D] (S : Serre C)

private theorem inverts {F : AF C D} (e : F.RightExact)
    (n : ∀ X, S.null X → IsZeroA (F X))
    (m : ∀ ⦃X Y : C⦄ ⦃f : Mor X Y⦄, f.Monic → len D (F X) ≤ len D (F Y)) :
    F.Inverts S.Weak := by
  intro X Y f hf
  have epi : (F.map f).Epic :=
    (e f.exact_range f.range.proj_epic).1.epic_iff.mpr ((n _ hf.2).eq_to _)
  have mono : (F.map f.factor).Monic :=
    (e f.short_factor.exact f.factor_epic).1.monic_iff.mpr ((n _ hf.1).eq_from _)
  have h : len D (F X) = len D (F Y) :=
    le_antisymm (((len D).monic_le mono).trans (m f.range.incl_monic))
      ((len D).epic_le epi)
  rw [(len_faithful D).isIso_iff, h, (len D).rk_epic epi]
  exact ⟨rfl,rfl⟩

end

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

/-- An evaluated profile inequality yields a mean length inequality. -/
theorem mean_le_mul (i : I) (X Y : C i) (b : ℝ)
    (h : ∀ᵐ e ∂R.law i, ∀ t, (evlen e).profile X t ≤ b * (evlen e).profile Y t) :
    R.mean i X ≤ b * R.mean i Y := by
  obtain ⟨_,hx⟩ := LocalCore.torsion X
  obtain ⟨_,hy⟩ := LocalCore.torsion Y
  rw [← killed_iff_tau] at hx hy
  rw [mean_apply, mean_apply, ← integral_const_mul]
  refine integral_mono_ae (R.integrable_scale i X) ((R.integrable_scale i Y).const_mul b) ?_
  filter_upwards [h] with e he
  change R.scale i e X ≤ b * R.scale i e Y
  rw [scale_apply, scale_apply, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (R.positive i).le
  rw [← (evlen e).integral_profile_total hx, ← (evlen e).integral_profile_total hy,
    ← integral_const_mul]
  exact integral_mono ((evlen e).integrableOn_profile hx)
    (((evlen e).integrableOn_profile hy).integrable.const_mul b) he

theorem len_le_mul [Serre.Available.{max u v}] (X Y : R.cat) (b : ℝ)
    (h : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, ∀ t,
        (evlen e).profile (X.rep i) t ≤ b * (evlen e).profile (Y.rep i) t) :
    len R.cat X ≤ b * len R.cat Y :=
  le_of_tendsto_of_tendsto (R.transfers X) ((R.transfers Y).const_mul b)
    (h.mono fun i => R.mean_le_mul i _ _ b)

theorem zero_of_product [Serre.Available.{max u v}] (X Y Z : R.cat)
    (p : ∀ i e t, (evlen e).profile (Z.rep i) t =
      (evlen e).profile (X.rep i) t * (evlen e).profile (Y.rep i) t) (h : IsZeroA Y) :
    IsZeroA Z := by
  obtain ⟨b,hb⟩ := (R.rep_moderate X).2
  apply len_faithful R.cat
  apply le_antisymm _ ((len R.cat).nonneg _)
  rw [← mul_zero b, ← (len R.cat).isZero h]
  apply R.len_le_mul
  filter_upwards [hb] with i hi
  filter_upwards [hi] with e he
  intro t
  rw [p]
  apply mul_le_mul_of_nonneg_right _ ((evlen e).profile_nonneg _ _)
  rw [← (evlen e).profile_clamp]
  exact ((evlen e).profile_anti _ (le_max_right _ _)).trans he

theorem Budget.of_product {R : LocalRecipe U C} {x y z : ∀ i, C i}
    (hx : R.Budget x) (hy : R.Budget y)
    (h : ∀ i e, (evlen e).profile (z i) 0 =
      (evlen e).profile (x i) 0 * (evlen e).profile (y i) 0) :
    R.Budget z := by
  obtain ⟨a,ha,hx⟩ := hx.pos
  obtain ⟨b,hy⟩ := hy
  refine ⟨a*b, ?_⟩
  filter_upwards [hx,hy] with i hx hy
  filter_upwards [hx,hy] with e hx hy
  rw [h]
  exact mul_le_mul hx hy ((evlen e).profile_nonneg _ _) ha.le

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

theorem Moderate.tensor {R : LocalRecipe U C} {x y : ∀ i, C i} (hx : R.Moderate x) (hy : R.Moderate y) :
    R.Moderate (fun i => x i ⊗ₒ y i) := by
  refine ⟨?_, hx.2.of_product hy.2 fun _ _ => profile_tensor ..⟩
  obtain ⟨d,h⟩ := hy.1
  exact ⟨d,h.mono fun _ h => h.tensor_left _⟩

instance : R.plan.full.MulClosed where
  mul := by
    intro x y hx hy
    exact Moderate.tensor hx hy

variable [Serre.Available.{max u v}]

instance : R.plan.Monoidal := by
  constructor
  intro X Y Z f w
  rw [← R.plan.quo.map_isIso_iff]
  refine inverts R.plan.negligible ((tLeft_rightExact X).seq R.plan.q_exact.rightExact) ?_ ?_ w
  · intro Y h
    apply R.zero_of_product (R.plan.q X) (R.plan.q Y)
    · intro i e t
      exact profile_tensor e (R.plan.eval i X) (R.plan.eval i Y) t
    · exact (R.plan.quo.null_iff_isZero _).mp h
  · intro Y Z f h
    rw [← one_mul (len R.cat ((tLeft X).seq R.plan.q Z))]
    apply R.len_le_mul
    refine Eventually.of_forall fun i => Eventually.of_forall fun e t => ?_
    change (evlen e).profile ((R.plan.eval i X) ⊗ₒ R.plan.eval i Y) t ≤
      1 * (evlen e).profile ((R.plan.eval i X) ⊗ₒ R.plan.eval i Z) t
    rw [one_mul, profile_tensor,profile_tensor]
    exact mul_le_mul_of_nonneg_left ((evlen e).profile_monic
      ((R.plan.eval_exact i).map_monic h) t) ((evlen e).profile_nonneg _ _)

theorem step_tensor (t : I → ℝ) (X Y : R.cat) :
    R.plan.step t (X ⊗ₒ Y) = X ◁ₐ R.plan.step t Y := by
  unfold ULPlan.step
  rw [← ULPlan.map_whiskerLeft]
  exact R.plan.map_congr _ _ fun i => tau_tensor _ (X.rep i) (Y.rep i)

end OAI.NumberTheory.Langlands.LocalRecipe
