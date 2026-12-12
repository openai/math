module

public import OAI.NumberTheory.Transcendence.Shared.InHull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Approximate combinations

For tracking bounded expansions and their error with a common precision budget.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence

open Real (exp log)

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Norm-bounded and approximable by a combination, with precision
relative to the bound. Natural logarithmic conventions. -/
def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)

namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}

theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1

theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩

theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl

theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩

theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩

theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)

theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb

theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd

theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this

variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}

theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩

theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le

end HullApprox
end OAI.NumberTheory.Transcendence
