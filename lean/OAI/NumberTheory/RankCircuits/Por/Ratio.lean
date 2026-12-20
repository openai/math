module

public import OAI.NumberTheory.RankCircuits.Por.Cruise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square Filter
open scoped Topology

namespace Grove
variable (r : Grove) {x ε : ℝˢ}

def ratio (j : ℤ) : ℝ := (r.prime.val:ℝ)^(-j)

def zoom (j : ℤ) (x : ℝˢ) := x * r.p.num^(-j)

lemma size (X : Size x ε) (j : ℤ) : Size (r.zoom j x) ε := by
  unfold zoom; trop [r.power (-j)]

lemma distill (X : Size x ε) (j : ℤ) : span ε (r.zoom j x) = span ε x * r.ratio j := by
  apply (r.size X j).span.unique
  unfold zoom
  rw [mul_div_right_comm,r.num_eq]
  apply X.span.mul
  unfold ratio
  rw [show (std (r.prime.val:ℝ)) ^ (-j) = std ((r.prime.val:ℝ)^(-j)) by standardize; rfl]
  trop

lemma real : 1 < (r.prime.val:ℝ) := by exact_mod_cast r.prime.property.one_lt

lemma ratio_pos (j : ℤ) : 0 < r.ratio j := zpow_pos (zero_lt_one.trans r.real) _

lemma ratio_lim : Tendsto r.ratio atTop (𝓝 0) := by
  have c : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop.mpr (fun n => (eventually_ge_atTop (n:ℤ)).mono fun i hi => by omega)
  apply (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt r.real).comp c)).congr'
  filter_upwards [eventually_ge_atTop (0:ℤ)] with j hj
  simp only [Function.comp_apply,ratio,zpow_neg,← zpow_natCast,Int.toNat_of_nonneg hj]


lemma zoom_lim (X : Size x ε) : Tendsto (fun j => span ε (r.zoom j x)) atTop (𝓝 0) := by
  simp only [r.distill X]
  simpa only [mul_zero] using r.ratio_lim.const_mul (span ε x)

end Grove

def AtMost {ι : Type*} (m : Filter ι) (f : ι → ℝ) (b : ℝ) :=
  ∃ g, (∀ j, f j ≤ g j) ∧ Tendsto g m (𝓝 b)

lemma atMost {ι : Type*} {m : Filter ι} {f g : ι → ℝ} {b}
    (l : Tendsto g m (𝓝 b)) (h : ∀ j, f j ≤ g j) : AtMost m f b := ⟨_,h,l⟩
