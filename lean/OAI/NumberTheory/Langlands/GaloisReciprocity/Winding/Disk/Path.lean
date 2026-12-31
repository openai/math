module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Paths on the sheet

Uniform thickness, and lifting polynomial flares.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open BLine ArithmeticIntersections Mixed
variable {p : Nat.Primes}

lemma exists_rad (p : Nat.Primes) {r : ℝ} (h : r < 1) :
    ∃ d : ℚ, 0 < d ∧ r ≤ pRad p d := by
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt h zero_lt_one)
  obtain ⟨hrs,hpos⟩ := max_lt_iff.mp hs
  obtain ⟨a,rfl⟩ := exists_pRad_eq p hpos
  rw [← pRad_zero p,pRad_lt_pRad] at hs'
  obtain ⟨d,hd,hda⟩ := exists_rat_btwn hs'
  exact ⟨d,by exact_mod_cast hd,hrs.le.trans (pRad_le_pRad.mpr hda.le)⟩

lemma teich_root {z : Ground p} (h : ‖z‖ < 1) : IsRoot (cpTeich z) := by
  obtain ⟨d,hd,hz⟩ := exists_rad p h
  exact (thick_cpTeich hd.le hz).isRoot hd

lemma root_add {x y : AinfC p} (hx : IsRoot x) (hy : IsRoot y) : IsRoot (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  exact ⟨_,lt_min ha hb,dvd_add (hx.mono (min_le_left ..)) (hy.mono (min_le_right ..))⟩

variable {U : Set (Paper p)} {x : Ground p → AinfC p}

lemma Path.thick (h : Path U x) : ∃ d : ℚ, 0 < d ∧ ∀ z, pt z ∈ U → Thick d (x z) := by
  induction h with
  | const hy =>
    obtain ⟨a,ha,h⟩ := hy
    exact ⟨a,ha,fun _ _ => h⟩
  | monomial c n h =>
    obtain ⟨r,hr,h⟩ := h
    obtain ⟨d,hd,hr⟩ := exists_rad p hr
    exact ⟨d,hd,fun z hz => thick_cpTeich hd.le ((h z hz).trans hr)⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha,hx⟩ := ih
    obtain ⟨b,hb,hy⟩ := ik
    exact ⟨_,lt_min ha hb,fun z hz => dvd_add
      ((hx z hz).mono (min_le_left ..)) ((hy z hz).mono (min_le_right ..))⟩

lemma Path.root (h : Path U x) {z} (hz : pt z ∈ U) : IsRoot (x z) := by
  obtain ⟨a,ha,h⟩ := h.thick
  exact (h z hz).isRoot ha

lemma exists_sharp (p : Nat.Primes) (a : Cp p) : ∃ z : Ground p, z.sharp = a :=
  Tilt.surjective_sharp a

lemma theta_teich {z : Ground p} (h : ‖z‖ ≤ 1) : theta p (cpTeich z) = z.sharp := by
  rw [cpTeich_eq h,theta,RingHom.comp_apply,Ainf.theta_teichmuller]
  rfl

lemma teich_zero (p : Nat.Primes) : cpTeich (0 : Ground p) = 0 := by
  rw [cpTeich_eq (by simp)]
  exact WittVector.teichmuller_zero _

lemma lift_path (hU : ∀ z, pt z ∈ U → ‖z‖ ≤ 1) {F : Polynomial (Cp p)}
    (hF : ∀ n, ‖F.coeff n‖ < 1) {y} (hy : IsRoot y) (he : F.eval 0 = theta p y) :
    ∃ x, Path U x ∧ x 0 = y ∧ ∀ z, pt z ∈ U → theta p (x z) = F.eval z.sharp := by
  simp only [Polynomial.eval_eq_sum_range]
  generalize F.natDegree = n
  induction n with
  | zero => exact ⟨_, Path.const hy, rfl, fun z _ => by
      simp [Polynomial.coeff_zero_eq_eval_zero, he]⟩
  | succ n ih =>
    obtain ⟨x,hx,h0,h⟩ := ih
    obtain ⟨c,hc⟩ := exists_sharp p (F.coeff (n+1))
    have hs : ‖c‖ < 1 := by rw [← Tilt.norm_sharp,hc]; exact hF _
    have hb z (hz : pt z ∈ U) : ‖c*z^(n+1)‖ ≤ ‖c‖ := by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hU z hz))
    refine ⟨_, hx.add (.monomial c (n+1) ⟨_,hs,hb⟩), ?_, ?_⟩
    · simp [h0,teich_zero]
    intro z hz
    rw [map_add,h z hz,theta_teich ((hb z hz).trans hs.le),map_mul,map_pow,hc,
      Finset.sum_range_succ _ (n+1)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
