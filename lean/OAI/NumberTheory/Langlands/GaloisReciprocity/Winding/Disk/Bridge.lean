module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Spread
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Path
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Collar
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Annular amplification bridge

For a fan, the first n tips are interpolated on a short annulus by
monomials. The center (point 1) is in its interior and the inner collar
reaches time 1 on all tips. Thus a PSH test, nonpositive when times are
antitone and sufficiently high at the center, stays relatively high at
some inner sample, by affine comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open BLine ArithmeticIntersections Mixed Real Set
variable {p : Nat.Primes}

/-- Test bridge on fan arms. -/
structure Bridge (w : Cp p) (f : Fan p) (d : ℝ) (n : ℕ) (a : ℝ)
    (U : Set (Paper p)) (u : Ground p → ℕ → ℝ) (y : Ground p → ℕ → AinfC p) : Prop where
  isOpen : IsOpen U
  harm (i) : HarmOn U (fun z => u z i)
  path {i} : i < n → Path U (fun z => y z i)
  start : u 1 = f.t
  tips : y 1 = f.tip
  bounds {z i} : pt z ∈ U → i < n → u z i ∈ Ioc 0 (1+a)
  depth {z i} : pt z ∈ U → i < n →
    dist (theta p (y z i)) w = exp (-(d * u z i))
  amplify {η} : 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ ⦃g⦄, WPSHOn U g → -δ < g 1 →
    (∀ z, pt z ∈ U → Antitone (u z) → g z ≤ 0) →
      ∃ z, pt z ∈ U ∧ (∀ i, 1 ≤ u z i) ∧ -η < g z

private def rad (b s : ℝ) := exp (-(b*s))
private def band (p : Nat.Primes) (b l h : ℝ) :=
  {x : Paper p | x 0 ∈ Ioo (rad b h) (rad b l)}
private def age (b : ℝ) (z : Ground p) := (-b⁻¹) * log ‖z‖

variable {b l h : ℝ} {z : Ground p}

private lemma rad_anti (hb : 0 < b) : StrictAnti (rad b) :=
  fun _ _ h => exp_lt_exp.mpr (neg_lt_neg ((mul_lt_mul_iff_right₀ hb).mpr h))

private lemma band_open : IsOpen (band p b l h) :=
  isOpen_Ioo.preimage (continuous_eval _)

private lemma age_one (b) : age b (1 : Ground p) = 0 := by simp [age]

private lemma harm_age : HarmOn (band p b l h) (age b) := by
  intro x hx
  have h0 := lt_trans (exp_pos _) hx.1
  simpa only [dist_zero_right] using! (harmAt_log_dist h0).const_mul (-b⁻¹)

private lemma rad_age (hb : 0 < b) (hz : pt z ∈ band p b l h) :
    rad b (age b z) = ‖z‖ := by
  have h0 : 0 < ‖z‖ := by simpa using lt_trans (exp_pos _) hz.1
  rw [rad,age,neg_mul,mul_neg,neg_neg,mul_inv_cancel_left₀ hb.ne',exp_log h0]

private lemma age_mem (hb : 0 < b) (hz : pt z ∈ band p b l h) :
    age b z ∈ Ioo l h := by
  constructor <;> apply (rad_anti hb).lt_iff_gt.mp <;> rw [rad_age hb hz]
  · simpa using hz.2
  · simpa using hz.1

private lemma amplify_band (p : Nat.Primes) (hb : 0 < b) (hl : l < 0) (hh : 1 < h)
    {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃g⦄, WPSHOn (band p b l h) g → -δ < g 1 →
      (∀ z, pt z ∈ band p b l h → age b z ≤ 0 → g z ≤ 0) →
        ∃ z, pt z ∈ band p b l h ∧ 1 ≤ age b z ∧ -η < g z := by
  obtain ⟨c,hlc,hc⟩ := exists_between hl
  have hh0 := zero_lt_one.trans hh
  have hp := sub_pos.mpr (hc.trans hh0)
  let q := η / (h-c)
  have hq : 0 < q := div_pos he hp
  refine ⟨_, mul_pos hq (neg_pos.mpr hc), fun g hg h1 hout => ?_⟩
  have hcpt := (compact_eval_le (0 : Ground p) (rad b c)).inter_right
    (isClosed_le (continuous_const (y := rad b 1)) (continuous_eval 0))
  by_contra! hn
  have hps := hg.add ((harm_age.sub (harmOn_const c)).const_mul q).wpshOn
  have hone : 0 < g 1 + q * (age b (1 : Ground p) - c) := by
    rw [age_one,zero_sub]; exact neg_lt_iff_pos_add.mp h1
  refine hone.not_ge (collar (z := 1) band_open hcpt ?_ ?_ hps ?_)
  · rintro x ⟨hx,hx'⟩
    exact ⟨(rad_anti hb hh).trans_le hx',lt_of_le_of_lt hx (rad_anti hb hlc)⟩
  · simpa [band,rad] using And.intro (rad_anti hb hh0) (rad_anti hb hl)
  intro z hz hpos
  have hbound : q * (age b z - c) ≤ η :=
    (mul_le_mul_of_nonneg_left (sub_le_sub (age_mem hb hz).2.le le_rfl) hq.le).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  have hal : c ≤ age b z := by
    by_contra! ha
    exact hpos.not_ge (add_nonpos (hout z hz (ha.trans hc).le)
      (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr ha.le)))
  have hau : age b z ≤ 1 := by
    by_contra! ha
    exact hpos.not_ge ((add_le_add (hn z hz ha.le) hbound).trans_eq (neg_add_cancel _))
  simpa [rad_age hb hz] using And.intro ((rad_anti hb).antitone hal)
    ((rad_anti hb).antitone hau)

variable {d : ℝ} {w : Cp p} {f : Fan p}

private lemma exponents (hf : f.OK d w) (n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ m : ℕ → ℕ, ∀ i < n, d*(1-f.t i) = m i * b := by
  choose t ht using hf.rat
  let q i := 1 - t i
  let D := ∏ i ∈ Finset.range n, (q i).den
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (q i).den_pos)
  refine ⟨_,div_pos hf.pos hD, fun i => (q i).num.toNat * (D / (q i).den), fun i hi => ?_⟩
  have he : (q i : ℝ) = 1 - f.t i := by simp [q, ht]
  have hq : 0 ≤ q i :=
    Rat.cast_nonneg (K := ℝ) |>.mp (by rw [he]; exact sub_nonneg.mpr (hf.bounds i).2.le)
  have hd : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_range.mpr hi)
  have hmul : (q i : ℝ)*D = ((q i).num.toNat * (D/(q i).den) : ℕ) := by
    have heq : q i * D = ((q i).num.toNat * (D/(q i).den) : ℕ) := by
      rw [Nat.cast_mul, ←Int.cast_natCast (R := ℚ) (q i).num.toNat,
        Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), ←Rat.mul_den_eq_num,
        mul_assoc, ←Nat.cast_mul, Nat.mul_div_cancel' hd]
    exact_mod_cast heq
  rw [←he, ←hmul,mul_assoc,mul_div_cancel₀ _ hD.ne',mul_comm]

lemma Fan.OK.bridge (hf : f.OK d w) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ U u y, Bridge w f d n a U u y := by
  obtain ⟨b,hb,m,hm⟩ := exponents hf n
  obtain ⟨s,hs,hs'⟩ := exists_between (hf.bounds n).1
  let U := band p b (-s) (1+a)
  let u (z : Ground p) i := f.t i + (1-f.t i)*age b z
  have ht i := sub_nonneg.mpr (hf.bounds i).2.le
  have hu z i (hz : pt z ∈ U) (hi : i < n) : u z i ∈ Icc (f.t n - s) (1+a) := by
    obtain ⟨hl,hr⟩ := age_mem hb hz
    unfold u
    constructor
    · linarith only [hf.anti hi.le, mul_le_mul_of_nonneg_left hl.le (ht i),
        mul_nonneg (hf.bounds i).1.le hs.le]
    · linarith only [mul_le_mul_of_nonneg_left hr.le (ht i),
        mul_nonneg (hf.bounds i).1.le ha.le]
  have he z i (hz : pt z ∈ U) (hi : i < n) :
      ‖f.c i*z^(m i)‖ = exp (-(d*u z i)) := by
    rw [norm_mul,hf.norm,norm_pow,←rad_age hb hz,rad,←exp_nat_mul,←exp_add]
    unfold u
    rw [mul_add d,←mul_assoc d (1-_),hm i hi]
    congr 1; ring
  have hr : exp (-(d*(f.t n-s))) < 1 :=
    exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hf.pos (sub_pos.mpr hs')))
  have hbnd z i (hz : pt z ∈ U) (hi : i < n) :
      ‖f.c i*z^(m i)‖ ≤ exp (-(d*(f.t n-s))) := by
    rw [he z i hz hi,exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hu z i hz hi).1 hf.pos.le
  refine ⟨U,u,fun z i => f.base + cpTeich (f.c i*z^(m i)),band_open,
    fun i => (harmOn_const _).add (harm_age.const_mul _),
    fun {i} hi => (Path.const hf.root).add (.monomial _ _ ⟨_,hr,fun z hz => hbnd z i hz hi⟩),
    by ext; simp [u,age_one], by funext i; simp [Fan.tip],
    fun {z i} hz hi => ⟨(sub_pos.mpr hs').trans_le (hu z i hz hi).1, (hu z i hz hi).2⟩,
    ?_, ?_⟩
  · intro z i hz hi
    rw [map_add,hf.center,theta_teich ((hbnd z i hz hi).trans hr.le),dist_eq_norm_sub,
      add_sub_cancel_left,Tilt.norm_sharp,he z i hz hi]
  intro η hη
  obtain ⟨δ,hδ,h⟩ := amplify_band p hb (neg_lt_zero.mpr hs) (lt_add_of_pos_right _ ha) hη
  refine ⟨δ,hδ,fun g hg h1 hout => ?_⟩
  obtain ⟨z,hz,hage,hg⟩ := h hg h1 fun z hz hlow => hout z hz fun _ _ hij =>
    add_le_add (hf.anti hij) (mul_le_mul_of_nonpos_right
      (sub_le_sub le_rfl (hf.anti hij)) hlow)
  exact ⟨z,hz,fun i => by unfold u; linarith only [mul_le_mul_of_nonneg_left hage (ht i)],hg⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
