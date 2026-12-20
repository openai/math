module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Passive
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve


open OAI.NumberTheory.Transcendence UpperHalfPlane Filter Topology
open ZMod (stdAddChar)

/-- Theta stripped of its initial exponential, rescaled. -/
private def strip (τ : ℍ) (z : ℂ) :=
  -tatePeriod * ex (z/2) * theta τ z

private lemma strip_eq (τ : ℍ) (z : ℂ) :
    strip τ z = Poch.P (ex τ) (ex z) * Poch.P (ex τ) (ex (τ-z)) /
      Poch.P (ex τ) (ex τ)^2 := by
  rw [strip, theta, ex_neg]
  field_simp [tatePeriod_ne_zero, ex_ne]

private lemma strip_sub {τ : ℍ} {x y : ℂ} (hx : x ∉ lat τ) (hy : y ∉ lat τ) :
    weierX τ x - weierX τ y = ex x *
      (strip τ (x+y) * strip τ (y-x) / (strip τ x * strip τ y)^2) := by
  rw [weierX, weierX, ← sub_div, ← neg_sub, ← Kron.prod_neg hx hy, kron, kron,
    theta_neg, add_comm (-x), ← sub_eq_add_neg]
  unfold strip
  have e : ex x = ex (x/2)^2 := by rw [sq, ← ex_add, add_halves]
  rw [add_div, ex_add, sub_div, ex_sub, e]
  field_simp [tatePeriod_ne_zero, ex_ne, theta_ne hx, theta_ne hy]

variable {N : ℕ} {P Q : Col N}

lemma asRow_zero : asRow (0 : Col N) = 0 := row_ext (neg_zero) rfl

lemma asRow_add (P Q : Col N) : asRow (P+Q) = asRow P + asRow Q :=
  row_ext (neg_add _ _) rfl

lemma asRow_neg (P : Col N) : asRow (-P) = -asRow P := row_ext rfl rfl

lemma asRow_injective : Function.Injective (@asRow N) :=
  fun _ _ e => Prod.ext (congrFun e 1) (neg_injective (congrFun e 0))

lemma asRow_ne (hP : P ≠ 0) : asRow P ≠ 0 := asRow_zero ▸ asRow_injective.ne hP

/-- Distinct up to sign and both nonzero. -/
structure Apart {N} (P Q : Col N) : Prop where
  left : P ≠ 0
  right : Q ≠ 0
  sum : P + Q ≠ 0
  diff : P - Q ≠ 0

lemma Apart.symm (h : Apart P Q) : Apart Q P where
  left := h.right
  right := h.left
  sum := add_comm P Q ▸ h.sum
  diff := neg_sub P Q ▸ neg_ne_zero.mpr h.diff

lemma Apart.neg_left (h : Apart P Q) : Apart (-P) Q where
  left := neg_ne_zero.mpr h.left
  right := h.right
  sum := by rw [add_comm, ← sub_eq_add_neg]; exact h.symm.diff
  diff := by rw [← neg_add']; exact neg_ne_zero.mpr h.sum

/-- Shortest distance norm. -/
def spanZ (a : ZMod N) : ℕ := min a.val (-a).val

lemma spanZ_neg (a : ZMod N) : spanZ (-a) = spanZ a := by
  rw [spanZ, spanZ, neg_neg, min_comm]

variable [NeZero N]

lemma tx_neg (hP : P ≠ 0) : tx (-P) = tx P := by
  funext τ
  exact (torsionX_eq (asRow_ne (neg_ne_zero.mpr hP)) (asRow_ne hP) τ).mpr
    (Or.inr (by rw [asRow_neg, neg_add_cancel]))

lemma Apart.tx_ne (h : Apart P Q) (τ : ℍ) : (tx P - tx Q) τ ≠ 0 := by
  rw [Pi.sub_apply, sub_ne_zero, tx, tx, Ne,
    torsionX_eq (asRow_ne h.left) (asRow_ne h.right), ← asRow_add]
  exact not_or.mpr ⟨asRow_injective.ne (sub_ne_zero.mp h.diff), asRow_ne h.sum⟩

omit [NeZero N] in
lemma spanZ_zero : spanZ (0 : ZMod N) = 0 := by simp [spanZ]

omit [NeZero N] in
lemma spanZ_eq_zero (a : ZMod N) : spanZ a = 0 ↔ a = 0 := by
  rw [← nonpos_iff_eq_zero, spanZ, min_le_iff]; simp [ZMod.val_eq_zero]

lemma spanZ_half (a : ZMod N) : spanZ a + spanZ a ≤ N := by
  by_cases ha : a = 0
  · simp [ha, spanZ_zero]
  have : NeZero a := ⟨ha⟩
  rw [spanZ, ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt a
  omega

lemma dewdrop_ne (hP : P ≠ 0) : dewdrop P ≠ 0 := by
  rw [dewdrop]
  split
  next e =>
    rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))]
    exact ZMod.injective_stdAddChar.ne (fun h => hP (Prod.ext h.symm e))
  exact one_ne_zero

variable (v : AbsoluteValue ℂ ℝ)

lemma v_char (a : ZMod N) : v (stdAddChar a) = 1 := by
  apply (pow_left_strictMonoOn₀ (NeZero.ne N)).injOn (v.nonneg _) zero_le_one
  dsimp only
  rw [← map_pow, char_pow, map_one, one_pow]

lemma v_dewdrop_neg (P : Col N) : v (dewdrop (-P)) = v (dewdrop P) := by
  simp only [dewdrop, Prod.snd_neg, neg_eq_zero]
  split
  · rw [Prod.fst_neg, AddChar.map_neg_eq_inv]
    have hn : stdAddChar P.1 ≠ 0 := v.pos_iff.mp (by rw [v_char]; positivity)
    rw [show 1 - (stdAddChar P.1)⁻¹ = -(1 - stdAddChar P.1) / stdAddChar P.1 by
      field_simp; ring, map_div₀, v_char, v.map_neg, div_one]
  · rfl

/-- Value of leading coefficient. -/
def bead (P Q : Col N) : ℝ :=
  v (dewdrop (P+Q)) * v (dewdrop (P-Q)) /
    (v (dewdrop P) * v (dewdrop Q))^2

lemma bead_symm (P Q : Col N) : bead v Q P = bead v P Q := by
  rw [bead, bead, add_comm Q, ← neg_sub P Q, v_dewdrop_neg, mul_comm (v (dewdrop Q))]

lemma bead_neg (P Q : Col N) : bead v (-P) Q = bead v P Q := by
  rw [bead_symm v Q (-P), bead_symm v Q P, bead, bead, ← sub_eq_add_neg,
    sub_neg_eq_add, v_dewdrop_neg, mul_comm]

private structure Offset (P : Col N) (x : ℍ → ℂ) (i : ℕ) : Prop where
  index : (i : ZMod N) = -P.2
  phase (τ : ℍ) : ex (x τ) = stdAddChar P.1 * q N τ ^ i

private lemma offset_arg (P : Col N) :
    Offset P (arg (asRow P)) (-P.2).val :=
  ⟨ZMod.natCast_zmod_val _, ex_arg (asRow P)⟩

variable {x y : ℍ → ℂ} {i k : ℕ}

private lemma Offset.add (hx : Offset P x i) (hy : Offset Q y k) :
    Offset (P+Q) (x+y) (i+k) where
  index := by rw [Nat.cast_add, hx.index, hy.index, Prod.snd_add, neg_add]
  phase τ := by rw [Pi.add_apply, ex_add, hx.phase, hy.phase, Prod.fst_add,
    AddChar.map_add_eq_mul, pow_add]; ring

private lemma Offset.sub (hx : Offset P x i) (hy : Offset Q y k) (hik : k ≤ i) :
    Offset (P-Q) (x-y) (i-k) where
  index := by rw [Nat.cast_sub hik, hx.index, hy.index, Prod.snd_sub]; abel
  phase τ := by
    rw [Pi.sub_apply, ex_sub, hx.phase, hy.phase, Prod.fst_sub, sub_eq_add_neg P.1,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, pow_sub₀ _ (q_ne _ _)]
    · ring
    exact hik

private lemma offset_id : Offset (0 : Col N) (fun τ => τ) N where
  index := by simp
  phase τ := by
    rw [Prod.fst_zero, AddChar.map_zero_eq_one, one_mul, q_pow]
    simpa [q] using ex_q (↑(1:ℕ)) τ

private lemma Offset.poch (hx : Offset P x i) :
    Tendsto (fun τ : ℍ => Poch.P (ex τ) (ex (x τ))) atImInfty
      (𝓝 (if i = 0 then dewdrop P else 1)) := by
  have H {P : Col N} {x i} (hh : Offset P x i) :
      Tendsto (fun τ => ex (x τ)) atImInfty (𝓝 (stdAddChar P.1 * 0^i)) := by
    simp_rw [hh.phase]
    exact ((tendsto_q_zero N).pow _).const_mul _
  have h := H (offset_id (N := N))
  rw [zero_pow (NeZero.ne N), mul_zero] at h
  have l := ((Poch.P_joint (q := 0) (by simp) _).ana.continuousAt.tendsto.comp
    (h.prodMk_nhds (H hx)))
  dsimp only [Function.comp_def] at l
  rw [Poch.zero_P] at l
  split
  next hi =>
    have hz : P.2 = 0 := neg_eq_zero.mp (by rw [← hx.index, hi, Nat.cast_zero])
    rw [dewdrop, ite_eq_left hz]
    simpa [hi] using l
  next hi => simpa [hi] using l

private lemma Offset.strip_lim (hx : Offset P x i) (hi : i ≤ N) :
    ∃ a, v a = v (dewdrop P) ∧
      Tendsto (fun τ : ℍ => strip τ (x τ)) atImInfty (𝓝 a) := by
  have hd := (offset_id (N := N)).poch
  have hn := NeZero.ne N
  rw [ite_eq_right hn] at hd
  simp_rw [strip_eq]
  refine ⟨_, ?_, (hx.poch.mul (offset_id.sub hx hi).poch).div
    (hd.pow 2) (by simp)⟩
  rw [one_pow, div_one, zero_sub]
  rcases hi.eq_or_lt with rfl | h
  · rw [ite_eq_right hn, tsub_self, ite_eq_left rfl, one_mul, v_dewdrop_neg]
  rw [ite_eq_right (by omega : N-i ≠ 0), mul_one]
  split
  · rfl
  next hi =>
    have hp : P.2 ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) h)
        ((ZMod.natCast_eq_zero_iff ..).mp (by rw [hx.index, e, neg_zero]))
    rw [dewdrop, ite_eq_right hp]

lemma Apart.bead_pos (h : Apart P Q) : 0 < bead v P Q :=
  div_pos (mul_pos (v.pos (dewdrop_ne h.sum)) (v.pos (dewdrop_ne h.diff)))
    (pow_pos (mul_pos (v.pos (dewdrop_ne h.left)) (v.pos (dewdrop_ne h.right))) 2)

/-- Asymptotic formula. -/
def Cord (P Q : Col N) : Prop :=
  ∃ a, v a = bead v P Q ∧
    Tendsto (fun τ : ℍ => (tx P - tx Q) τ / q N τ ^ min (spanZ P.2) (spanZ Q.2))
      atImInfty (𝓝 a)

private lemma cord_base (h : Apart P Q)
    (hp : (-P.2).val = spanZ P.2) (hq : (-Q.2).val = spanZ Q.2)
    (hle : spanZ P.2 ≤ spanZ Q.2) : Cord v P Q := by
  have hx := offset_arg P
  have hy := offset_arg Q
  rw [hp] at hx
  rw [hq] at hy
  have := spanZ_half Q.2
  obtain ⟨a, ha, la⟩ := hx.strip_lim v (by omega)
  obtain ⟨b, hb, lb⟩ := hy.strip_lim v (by omega)
  obtain ⟨c, hc, lc⟩ := (hx.add hy).strip_lim v (by omega)
  obtain ⟨d, hd, ld⟩ := (hy.sub hx hle).strip_lim v (by omega)
  have ha₀ : a ≠ 0 := v.pos_iff.mp (ha.symm ▸ v.pos (dewdrop_ne h.left))
  have hb₀ : b ≠ 0 := v.pos_iff.mp (hb.symm ▸ v.pos (dewdrop_ne h.right))
  refine ⟨_, ?_, (((lc.mul ld).div ((la.mul lb).pow 2)
    (pow_ne_zero _ (mul_ne_zero ha₀ hb₀))).const_mul (stdAddChar P.1)).congr ?_⟩
  · rw [map_mul, v_char, one_mul, map_div₀, map_pow, map_mul, map_mul, ha, hb, hc, hd,
      ← neg_sub P Q, v_dewdrop_neg, bead]
  · intro τ
    change _ = (weierX τ (arg (asRow P) τ) - weierX τ (arg (asRow Q) τ)) / _
    rw [strip_sub (arg_not_mem (asRow_ne h.left) τ)
      (arg_not_mem (asRow_ne h.right) τ), hx.phase, min_eq_left hle,
      mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (q_ne _ _))]
    rfl

lemma Cord.symm {v : AbsoluteValue ℂ ℝ} (h : Cord v P Q) : Cord v Q P := by
  obtain ⟨a, ha, l⟩ := h
  refine ⟨-a, by rw [v.map_neg, bead_symm, ha], l.neg.congr (fun τ => ?_)⟩
  rw [← neg_div, ← Pi.neg_apply, neg_sub, min_comm]

private lemma cord_orient (P : Col N) :
    ∃ R : Col N, (-R.2).val = spanZ R.2 ∧
      (∀ {Q}, Apart P Q → Apart R Q ∧ (Cord v R Q → Cord v P Q)) := by
  rcases le_total (-P.2).val P.2.val with h | h
  · exact ⟨P, (min_eq_right h).symm, fun h => ⟨h, id⟩⟩
  refine ⟨-P, ?_, fun {Q} h => ⟨h.neg_left, ?_⟩⟩
  · rw [Prod.snd_neg, spanZ_neg, neg_neg, spanZ, min_eq_left h]
  · rw [Cord, bead_neg, tx_neg h.left, Prod.snd_neg, spanZ_neg]
    exact id

theorem Apart.cord (h : Apart P Q) : Cord v P Q := by
  obtain ⟨R,hR,f⟩ := cord_orient v P
  obtain ⟨S,hS,g⟩ := cord_orient v Q
  have e := g (f h).1.symm
  apply (f h).2
  apply Cord.symm
  apply e.2
  rcases le_total (spanZ S.2) (spanZ R.2) with l | l
  · exact cord_base v e.1 hS hR l
  · exact (cord_base v e.1.symm hR hS l).symm

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
