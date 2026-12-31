module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Durations
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Stability of negative tests
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN _root_.Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K} {A : Lab K} {I : Type*}

namespace Thorn

variable (z : Thorn G A) (o : State G A)

theorem energy_nonneg : 0 ≤ z.energy o := sq_nonneg _

theorem pulse_sub_sq (x y : State G A) :
    (z.pulse o x - z.pulse o y)^2 ≤ z.energy o * dist x y ^ 2 := by
  have h := CAT0.abs_quadrilateral (o ⊗ₑ z.base) z.test (y ⊗ₑ z.base) (x ⊗ₑ z.base)
  rw [dist_tens_tens_right, dist_tens_tens_right, dist_tens_tens_right, dist_comm y x,
      dist_comm z.test, dist_comm z.test] at h
  unfold pulse energy
  rw [← mul_pow, sq_le_sq, abs_of_nonneg (a := _ * _) (by positivity)]
  obtain ⟨lo,up⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linear_combination lo/2, by linear_combination up/2⟩

@[expose] noncomputable def heated (s : ℝ) : Thorn G A :=
  ⟨z.extra, warm z.base s, warm z.test s⟩

@[simp] theorem energy_heated (s : ℝ) :
    (z.heated s).energy (warm o s) = z.energy o := by
  change dist (warm o s ⊗ₑ warm z.base s) (warm z.test s) ^ 2 = _
  rw [← warm_tens, dist_warm]
  rfl

@[simp] theorem pulse_heated (s : ℝ) (x : State G A) :
    (z.heated s).pulse (warm o s) (warm x s) = z.pulse o x := by
  simp [pulse]

end Thorn

variable {r E m : ℝ} {o : State G A} {y : I → ℝ → State G A}

namespace Negative

theorem of_subsingleton [Subsingleton I] : Negative r E m o y := by
  let C := max 1 (2000 * m)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  exact ⟨C, C, fun _ ↦ False, hC, le_rfl, by
      have hm : 2000*m ≤ C := le_max_right ..
      linear_combination C/2000*hm,
    fun _ _ _ hn ↦ (hn (Subsingleton.elim ..)).elim, fun _ h ↦ h.elim,
    fun _ _ _ _ hn ↦ (hn (Subsingleton.elim ..)).elim⟩

theorem mono (h : Negative r E m o y) {m' : ℝ} (hm : m' ≤ m) : Negative r E m' o y := by
  obtain ⟨C,γ,f,g,g',mc,p⟩ := h
  exact ⟨C,γ,f,g,g',(mul_le_mul_of_nonneg_right hm (g.le.trans g')).trans mc,p⟩

theorem heated (h : Negative r E m o y) (s : ℝ) :
    Negative r E m (warm o s) (fun i t ↦ warm (y i t) s) := by
  obtain ⟨C,γ,f,g,g',mc,p,q,r⟩ := h
  refine ⟨C,γ,f,g,g',mc,p,fun i hi ↦ ?_,by simpa only [dist_warm]⟩
  obtain ⟨z,b,hb⟩ := q i hi
  exact ⟨z.heated s,b,by simp only [Thorn.energy_heated, Thorn.pulse_heated]; exact hb⟩

variable {C γ : ℝ}

private theorem m_small (g : 0 < γ) (hc : γ ≤ C) (mc : m * C ≤ γ^2 / 2000) :
    m ≤ γ/2000 := by
  rw [← mul_le_mul_iff_left₀ (g.trans_le hc)]
  linear_combination mc + γ/2000 * hc

private theorem pulse_small (g : 0 < γ) (hc : γ ≤ C) (mc : m * C ≤ γ^2 / 2000)
    (hE : 0 ≤ E) (hr : 0 ≤ r) (hm : 0 < m) (z : Thorn G A) (hz : r * z.energy o ≤ E + C)
    {t : ℝ} (ht : 0 ≤ t)
    {a b : State G A} (h : (E + m) * (r * dist a b ^ 2) ≤ t^2 * m^2) :
    |r * z.pulse o a - r * z.pulse o b| ≤ t * (γ/4) := by
  have hc' := g.trans_le hc
  have mm : m^2 ≤ γ^2/16 := by
    rw [show γ^2/16 = (γ/4)^2 by ring]
    gcongr
    linarith [m_small g hc mc]
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs,
    ← mul_le_mul_iff_right₀ (show 0 < E+m by positivity)]
  have hmc : m * C ≤ γ^2/16 := mc.trans (by gcongr; norm_num)
  linear_combination
    (E+m)*r^2 * (z.pulse_sub_sq o a b) + (E+m)*r*dist a b^2 * hz +
    (E+C) * h + t^2*m * hmc + t^2*E * mm

private theorem move_metric (a b u v : State G A) :
    dist a b^2 ≤ 6 * (dist a u^2 + dist b v^2) + 3/2 * dist u v^2 := by
  have : dist a b ≤ dist a u + dist b v + dist u v :=
    (dist_triangle a u b).trans (by rw [dist_comm b v]; linarith [dist_triangle u v b])
  apply (pow_le_pow_left₀ dist_nonneg this 2).trans
  linear_combination 3 * sq_nonneg (dist a u - dist b v) +
    sq_nonneg (2*(dist a u + dist b v) - dist u v)/2

theorem copy (neg : Negative r E m o y) (hr : 0 ≤ r) (hE : 0 ≤ E) (hm : 0 < m)
    {x : I → ℝ → State G A}
    (h : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (E + m) * (r * dist (y i t) (x i t)^2) ≤ t^2 * m^2) :
    Negative r E (m/8) o x := by
  obtain ⟨C,γ,f,g,c,mc,d,n,p⟩ := neg
  refine ⟨2*C,γ/2,f,by positivity, by linarith, by linear_combination mc/4,d,?_,?_⟩
  · intro i fi
    obtain ⟨z,b,hb,hz,H0,H⟩ := n i fi
    refine ⟨z,b + γ/4,by linarith,by linarith,?_,?_⟩
    · filter_upwards [H0,h i,self_mem_nhdsWithin] with t u v ht
      linear_combination u + (abs_le.mp (pulse_small g c mc hE hr hm z hz (le_of_lt ht) v)).1
    · intro j hj
      filter_upwards [H j hj,h j,self_mem_nhdsWithin] with t u v ht
      linear_combination u + (abs_le.mp (pulse_small g c mc hE hr hm z hz (le_of_lt ht) v)).2
  · have h' (i : I) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        r * dist (y i t) (x i t)^2 ≤ t^2 * (γ/48) := by
      filter_upwards [h i] with t ht
      calc
        _ ≤ t^2 * m := by
          rw [← mul_le_mul_iff_right₀ hm]
          linear_combination ht + r * dist (y i t) (x i t)^2 * hE
        _ ≤ _ := by gcongr; linarith [m_small g c mc]
    intro i j fi fj hij
    filter_upwards [p i j fi fj hij,h' i,h' j] with t u v w
    linear_combination (2/3)*u + 4*v + 4*w +
      (2/3*r) * move_metric (y i t) (y j t) (x i t) (x j t)

end Negative
end OAI.NumberTheory.Langlands.LatticeModifications.Rates

/-!
## Passing a pulse estimate to the long chord

For the seed billing probe we first have a lower estimate against competitors
through a fixed short duration (`comp:probe` when using a negative test).
Passing to the long endpoint incurs a loss. A weighted triangle inequality
keeps this loss bounded independently of the variance.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Thorn

open EN

variable {K : LabelKit} {G : Geo K} {A : Lab K}

theorem reserve {r s : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hs : s < 1)
    (z : Thorn G A) {o x y : State G A} (hy : y = interp o x r) :
    (1-s*r) * (2 * z.pulse o y) - (1-r) * (s^2 * dist o y ^ 2 + z.energy o) ≤
      2 * (1-s) * (r * z.pulse o x) := by
  have h := le_response_reserving (x ⊗ₑ z.base) (o ⊗ₑ z.base) z.test
    hr hr' hs (z := y ⊗ₑ z.base) (by simp [hy, interp_tens])
  rw [dist_tens_tens_right, div_one, response, mul_one, dist_tens_tens_right,
    dist_comm z.test, dist_comm z.test] at h
  have hp := sub_pos.mpr hs
  unfold pulse energy
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) (1-s)*h

theorem reserve_approx {r s a k : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (z : Thorn G A) {o x y : State G A} (hy : y = interp o x r)
    (hs : s ≤ 1/2) (hk : 0 ≤ k) (hp : a ≤ z.pulse o y)
    (close : s^2 * dist o y ^ 2 + z.energy o - 2*s*a ≤ k) :
    a - k ≤ r * z.pulse o x := by
  have hs' : s < 1 := hs.trans_lt (by norm_num)
  have hrs : 0 ≤ 1-s*r := sub_nonneg.mpr <|
    (mul_le_of_le_one_left hr.le hs'.le).trans hr'
  have := sub_nonneg.mpr hr'
  rw [← mul_le_mul_iff_right₀ (mul_pos two_pos (sub_pos.mpr hs'))]
  linear_combination z.reserve hr hr' hs' hy + 2*(1-s*r)*hp + (1-r)*close + 2*k*hs + r*hk

/-- `V`: variance, `L`: pulse benchmark, `C`: fixed tolerance, all in
physical units (including rate). `D` short horizon, `h` probe duration.
Set `sign = -1` for negative tests, `1` for a probe along a competitor. -/
theorem long {h D T V L C sign : ℝ} (hD : 0 < D) (hh : 0 ≤ h) (hh' : h ≤ D/2)
    (hT : D ≤ T) (z : Thorn G A) {o x y : State G A} (hy : y = interp o x (D/T))
    (sg : sign = -1 ∨ sign = 1) (hC : 0 ≤ C) (bias : V - C ≤ sign * L)
    (probe : z.energy o ≤ h^2 * (V+C))
    (sample : dist o y ^ 2 ≤ D^2 * (V+C))
    (short : D * h * L ≤ z.pulse o y) :
    h * (L - 4*C*h/D) ≤ z.pulse o x / T := by
  have ht := hD.trans_le hT
  let s := sign * h / D
  have hs : s ≤ 1/2 := (div_le_iff₀ hD).mpr (by rcases sg with rfl|rfl <;> linarith)
  rw [← mul_le_mul_iff_right₀ hD, ← mul_div_assoc, ← div_mul_eq_mul_div D,
    show D * (h * (L - 4*C*h/D)) = D*h*L - 4*C*h^2 by field_simp]
  apply z.reserve_approx (div_pos hD ht) ((div_le_one ht).mpr hT) hy hs (by positivity) short
  have eq : s*D = sign*h := div_mul_cancel₀ _ hD.ne'
  have eq₂ : s^2 * D^2 = h^2 := by rw [← mul_pow,eq]; rcases sg with rfl|rfl <;> ring
  linear_combination s^2 * sample + probe + (2*h^2)*bias +
    (V+C)*eq₂ - (2*h*L)*eq

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Thorn
