module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-!
# Sweeping deficit into an earlier slit

An elementary quantitative way to recover from short tests:
augment the cost by the gap into a chosen earlier-aperture slit,
and show this still satisfies the upper slope estimate.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

variable {Λ : Type*} [Lattice Λ] [Ranked Λ]

variable [BT Λ] [RankCC Λ] {M : Λ} {L : ℝ → ℝ → Λ} {b : Law} {m i j t : ℝ}

private def extra (M : Λ) (L : ℝ → ℝ → Λ) (i t x : ℝ) :=
  slit M L i ((x-i)*t) ⊓ L x t

private theorem step (h : Fence M L m b) (hi : b.ok i)
    (ht : 0 ≤ t) {x y : ℝ} (hix : i ≤ x) (hxy : x ≤ y) (hy : b.ok y) :
    gap M (extra M L i t y) - gap M (extra M L i t x) ≤ m*t*((y-x)*b.B y) := by
  let U := extra M L i t
  let d := (y-x)*t
  let z := (y-i)*t
  have hz : 0 ≤ (x-i)*t := mul_nonneg (sub_nonneg.mpr hix) ht
  have e : z = (x-i)*t + d := by unfold z d; ring
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hxy) ht
  have hdz : d ≤ z := e.symm ▸ le_add_of_nonneg_left hz
  have si := h.isSlit hi.1
  have sy := h.isSlit hy.1
  have shiftUy : M ⊓ shift (U y) d = U x := by
    change M ⊓ shift (slit M L i z ⊓ L y t) d = slit M L i ((x-i)*t) ⊓ L x t
    rw [e,shift_inf,←h.clip (hi.1.trans hix) hxy ht,←si.delay' hz hd]
    change _ = _ ⊓ (M ⊓ shift (L y t) d)
    ac_rfl

  have slitUy : slit M L y d ≤ U y ⊔ shift M (-d) := by
    rw [← sy.short hd hdz]
    apply sup_le _ le_sup_right
    apply le_trans _ (sup_le_sup le_rfl (shift_mono (le_refl M) (neg_le_neg hdz)))
    change slit M L y z ≤ (slit M L i z ⊓ L y t) ⊔ shift M (-z)
    rw [inf_sup_assoc_of_le _ (si.lower (hd.trans hdz))]
    exact le_inf (h.slit_anti hi.1 (hix.trans hxy) z) (Reach.slit_le _ _ _ _ ht)
  calc
    _ = clip M (U y) d := by
      change gap M (U y) - gap M (U x) = _
      rw [clip,lower_eq_shift _ hd,gap_shift_left,neg_neg]
      congr 1
      rw [←shiftUy,gap,gap,←inf_assoc,inf_idem]
    _ = gap M (U y ⊔ shift M (-d)) := by rw [clip_eq_gap,lower_eq_shift _ hd,sup_comm]
    _ ≤ gap M (slit M L y d) := gap_anti_right slitUy M
    _ ≤ d * (m*b.B y) := by
      rw [sy.linear hd]
      exact mul_le_mul_of_nonneg_left (h.bound hy) hd
    _ = _ := by unfold d; ring

private theorem total (h : Fence M L m b) (hi : b.ok i)
    (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t) :
    gap M (extra M L i t j) ≤ m*(t*b.area j) := by
  let f x := gap M (extra M L i t (max i x))
  have s x y (hy : b.ok y) (hxy : x ≤ y) :
      f y - f x ≤ m*t*((y-x)*b.B y) := by
    have nn : 0 ≤ b.B y := b.zero ▸ b.mono b.ok_zero hy hy.1
    rcases le_total i y with hle | hle
    · unfold f
      rw [max_eq_right hle]
      apply (step h hi ht (le_max_left ..) (max_le hle hxy) hy).trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (le_max_right ..) _) nn) (mul_nonneg h.nonneg ht)
    · unfold f
      rw [max_eq_left hle,max_eq_left (hxy.trans hle),sub_self]
      exact mul_nonneg (mul_nonneg h.nonneg ht) (mul_nonneg (sub_nonneg.mpr hxy) nn)
  have c := b.integrated_upper hi hj hij (mul_nonneg h.nonneg ht)
    (f := f) (fun x y _ => s x y)
  have e : f i = cost M L i t := by
    simp only [f,max_self,extra,sub_self,zero_mul,(h.isSlit hi.1).zero,
      inf_eq_right.mpr (h.le hi.1 ht),cost]
  rw [e] at c
  unfold f at c
  rw [max_eq_right hij] at c
  linarith only [c,h.budget hi ht]

/-- The Sweep bound, uniform in endpoint depth. -/
public theorem Fence.sweep (h : Fence M L m b) (hi : b.ok i)
    (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t)
    {N z : ℝ} (hN : 0 ≤ N) (hz : z ≤ (j-i)*t) :
    gap (L j t) (L i N ⊔ shift M (-z)) ≤ m*(t*b.area j) - cost M L j t := by
  have d := total h hi hj hij ht
  let K := slit M L i ((j-i)*t)
  apply (gap_anti_right (show K ≤ _ from (Reach.slit_le M L i _ hN).trans
    (sup_le_sup le_rfl (shift_mono le_rfl (neg_le_neg hz)))) _).trans
  change gap M (K ⊓ L j t) ≤ _ at d
  rw [inf_comm,gap_of_le (inf_le_left.trans (h.le hj.1 ht))] at d
  rw [cost,gap_of_le (h.le hj.1 ht),gap]
  linarith only [d]

open Filter Topology

/-- Sweep on tiny masks. -/
public theorem View.tiny_sweep {A : Type*} [GeneralizedBooleanAlgebra A]
    {L : A → ℝ → ℝ → Λ} {μ : A → ℝ} (h : View M L μ b)
    (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in Mask.tiny, ∀ N z : ℝ, 0 ≤ N → z ≤ (j-i)*t →
      gap (L a j t) (L a i N ⊔ shift M (-z)) ≤ μ a * ε := by
  filter_upwards [Mask.eventually_lit.mp <| (h.attain hj ht).eventually
    (lt_mem_nhds (sub_lt_self (t*b.area j) hε))] with a ha N z hN hz
  apply ((h.fence a).sweep hi hj hij ht hN hz).trans
  rcases (h.nonneg a).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
    exact sub_nonpos.mpr (gap_nonneg ..)
  · have d := (lt_div_iff₀' he).mp (ha he)
    rw [mul_sub] at d
    linarith only [d]

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
