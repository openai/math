module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# An integral-totalizing positive real functional

We pick a real-linear totalization `av μ : (Ω → ℝ) →ₗ[ℝ] ℝ` of integration
against a measure μ, positive on all functions bounded a.e. by an integrable
function (whether measurable themselves or not). This will let us do arithmetic
on contact averages, without measurability side conditions on gate fields.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Langlands
open Filter _root_.MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded by an integrable function, a.e.. -/
def Modest (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, |f x| ≤ g x

variable {f g : Ω → ℝ}

lemma _root_.OAI.NumberTheory.Langlands.MeasureTheory.Integrable.modest (hf : Integrable f μ) : Modest μ f :=
  ⟨_, hf.abs, Eventually.of_forall fun _ => le_rfl⟩

namespace Modest

lemma zero (μ : Measure Ω) : Modest μ (fun _ => 0) :=
  (integrable_zero ..).modest

lemma mono (hg : Modest μ g) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : Modest μ f := by
  obtain ⟨b,b₁,b₂⟩ := hg
  exact ⟨b, b₁, (h.and b₂).mono fun _ hx => hx.1.trans hx.2⟩

lemma congr (hf : Modest μ f) (h : f =ᵐ[μ] g) : Modest μ g :=
  hf.mono (h.mono fun _ he => (congrArg _ he.symm).le)

lemma add (hf : Modest μ f) (hg : Modest μ g) : Modest μ (fun x => f x + g x) := by
  obtain ⟨a,a₁,a₂⟩ := hf
  obtain ⟨b,b₁,b₂⟩ := hg
  exact ⟨_, a₁.add b₁, (a₂.and b₂).mono fun _ hx =>
    (abs_add_le ..).trans (add_le_add hx.1 hx.2)⟩

lemma neg (hf : Modest μ f) : Modest μ (fun x => -f x) :=
  hf.mono (Eventually.of_forall fun _ => (abs_neg ..).le)

lemma abs (hf : Modest μ f) : Modest μ (fun x => |f x|) :=
  hf.mono (Eventually.of_forall fun _ => (abs_abs ..).le)

lemma sub (hf : Modest μ f) (hg : Modest μ g) : Modest μ (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (c : ℝ) (hf : Modest μ f) : Modest μ (fun x => c * f x) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_, ha.const_mul |c|, h.mono fun x hx =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg _))⟩

lemma const [IsFiniteMeasure μ] (c : ℝ) : Modest μ (fun _ => c) :=
  (integrable_const _).modest

end Modest

lemma av_exists (μ : Measure Ω) :
    ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ,
    (∀ f, Integrable f μ → L f = ∫ x, f x ∂μ) ∧
    (∀ f, Modest μ f → (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ L f) := by
  let S : Submodule ℝ (Ω → ℝ) :=
    { carrier := {f | Modest μ f}
      zero_mem' := Modest.zero μ
      add_mem' := Modest.add
      smul_mem' := fun c _ hx => Modest.mul c hx }
  let p : S →ₗ.[ℝ] ℝ :=
    { domain :=
        { carrier := {f | Integrable f.1 μ}
          zero_mem' := integrable_zero ..
          add_mem' := fun h h' => Integrable.add h h'
          smul_mem' := fun c _ h => Integrable.const_mul h c }
      toFun :=
        { toFun := fun f => ∫ x, f.1.1 x ∂μ
          map_add' := fun f g => integral_add f.2 g.2
          map_smul' := fun c f => integral_const_mul c _ } }
  let s : PointedCone ℝ S :=
    { carrier := {f | ∀ᵐ x ∂μ, 0 ≤ f.1 x}
      zero_mem' := by rw [Set.mem_ofPred_eq]; exact Eventually.of_forall fun _ => le_rfl
      add_mem' := by
        intro f g hf hg
        rw [Set.mem_ofPred_eq] at hf hg ⊢
        exact (hf.and hg).mono fun _ hx => add_nonneg hx.1 hx.2
      smul_mem' := by
        intro c f h
        rw [Set.mem_ofPred_eq] at h ⊢
        exact h.mono fun _ hx => mul_nonneg c.2 hx }
  have dense (y : S) : ∃ x : p.domain, x.val + y ∈ s := by
    obtain ⟨g,h₁,h₂⟩ := y.2
    exact ⟨⟨⟨g,h₁.modest⟩,h₁⟩, h₂.mono fun _ h => neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans h)⟩

  obtain ⟨l,e,n⟩ := riesz_extension s p (fun _ h => integral_nonneg_of_ae h) dense
  obtain ⟨L,hL⟩ := l.exists_extend
  have hL (x : S) : L x = l x := DFunLike.congr_fun hL x
  exact ⟨L, fun f h => (hL ⟨f,h.modest⟩).trans (e ⟨_,h⟩),
    fun f h hx => (n ⟨f,h⟩ hx).trans_eq (hL _).symm⟩

/-- A linear totalization of the integral, positive on the dominated functions. -/
def av (μ : Measure Ω) : (Ω → ℝ) →ₗ[ℝ] ℝ := (av_exists μ).choose

lemma av_integrable (hf : Integrable f μ) : av μ f = ∫ x, f x ∂μ :=
  (av_exists μ).choose_spec.1 f hf

lemma av_nonneg (hf : Modest μ f) (h : ∀ᵐ x ∂μ, 0 ≤ f x) : 0 ≤ av μ f :=
  (av_exists μ).choose_spec.2 f hf h

lemma av_congr (h : f =ᵐ[μ] g) : av μ f = av μ g := by
  rw [← sub_eq_zero, ← map_sub]
  have he : f - g =ᵐ[μ] 0 := h.mono fun _ hx => sub_eq_zero.mpr hx
  rw [av_integrable ((integrable_zero ..).congr he.symm), integral_congr_ae he]
  exact integral_zero ..

lemma av_mono (hf : Modest μ f) (hg : Modest μ g) (h : f ≤ᵐ[μ] g) :
    av μ f ≤ av μ g := by
  rw [← sub_nonneg, ← map_sub]
  exact av_nonneg (hg.sub hf) (h.mono fun _ hx => sub_nonneg.mpr hx)

lemma av_mono_integral (hf : Modest μ f) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) :
    av μ f ≤ ∫ x, g x ∂μ :=
  (av_mono hf hg.modest h).trans_eq (av_integrable hg)

lemma av_const [IsFiniteMeasure μ] (c : ℝ) :
    av μ (fun _ => c) = μ.real Set.univ * c :=
  (av_integrable (integrable_const c)).trans (integral_const c)

variable (μ) (f g)

lemma av_add : av μ (fun x => f x + g x) = av μ f + av μ g := map_add _ f g
lemma av_sub : av μ (fun x => f x - g x) = av μ f - av μ g := map_sub _ f g
lemma av_mul (c : ℝ) : av μ (fun x => c * f x) = c * av μ f := (av μ).map_smul c f
lemma av_mul' (c : ℝ) : av μ (fun x => f x * c) = av μ f * c := by
  simp only [mul_comm _ c, av_mul]
lemma av_div (c : ℝ) : av μ (fun x => f x / c) = av μ f / c := by
  simp only [div_eq_mul_inv, av_mul']
lemma av_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    av μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av μ (f i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun _ => (Finset.sum_apply ..).symm)

end OAI.NumberTheory.Langlands.BlochKato.Pump
