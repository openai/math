module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma iw_diagonal {x} (hx : x ∈ v.iw) : ‖x.a‖ = 1 ∧ ‖x.d‖ = 1 := by
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hx.1
  have l := IsUltrametricDist.norm_add_le_max (x.a*x.d) (-(x.b*x.c))
  rw [← sub_eq_add_neg, ← val_det, ht, le_max_iff, norm_neg, norm_mul, norm_mul] at l
  have ad := l.resolve_right ((lt_of_le_of_lt
    (mul_le_of_le_one_left (norm_nonneg _) hb) hx.2).not_ge)
  exact ⟨ha.antisymm (ad.trans (mul_le_of_le_one_right (norm_nonneg _) hd)),
         hd.antisymm (ad.trans (mul_le_of_le_one_left (norm_nonneg _) ha))⟩

def flap (r : ℝ) : Subgroup (GL2 v.F) where
  carrier := {x | x ∈ v.iw ∧ ‖x.b‖ ≤ max r 0}
  one_mem' := ⟨v.iw.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    refine ⟨v.iw.mul_mem hx hy, ?_⟩
    rw [mul_b]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_mul, norm_mul, (v.iw_diagonal hx).1, (v.iw_diagonal hy).2, one_mul, mul_one]
    exact max_le by' bx
  inv_mem' := by
    rintro x ⟨hx,bx⟩
    exact ⟨v.iw.inv_mem hx, by simpa [inv_b, (mem_ballG.mp hx.1).2.2.2.2] using bx⟩

lemma mem_flap {x} {r} : x ∈ v.flap r ↔ x ∈ v.iw ∧ ‖x.b‖ ≤ max r 0 := Iff.rfl

lemma flap_compact (r : ℝ) : IsCompact (v.flap r : Set (GL2 v.F)) :=
  v.iw_compact.inter_right (isClosed_le
    (show Continuous (fun x : GL2 v.F => ‖x.b‖) by fun_prop) (continuous_const (y := max r 0)))

lemma flap_mono : Monotone v.flap := fun _ _ h _ hx =>
  ⟨hx.1,hx.2.trans (max_le_max h le_rfl)⟩

lemma flap_one : v.flap 1 = v.iw := by
  ext x
  rw [mem_flap,max_eq_left zero_le_one]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx,(mem_ballG.mp hx.1).2.1⟩⟩

lemma flap_zero {x} : x ∈ v.flap 0 ↔ x ∈ v.iw ∧ x.b = 0 := by simp [mem_flap]

lemma flap_clear {r : ℝ} (r0 : 0 ≤ r) {x} (hx : x ∈ v.flap r) :
    ∃ b : v.F, ‖b‖ ≤ r ∧ ∃ y ∈ v.flap 0, x = upper b * y := by
  let b := x.b / x.d
  have hd := (v.iw_diagonal hx.1).2
  have nb : ‖b‖ = ‖x.b‖ := by simp [b,hd]
  have bi : upper b ∈ v.iw := v.upper_mem_iw.mpr
    (nb.le.trans (mem_ballG.mp hx.1.1).2.1)
  refine ⟨b,by simpa [nb, max_eq_left r0] using (nb.le.trans hx.2),
    (upper b)⁻¹ * x, v.flap_zero.mpr ⟨v.iw.mul_mem (v.iw.inv_mem bi) hx.1, ?_⟩,
    (mul_inv_cancel_left ..).symm⟩
  have d0 : x.d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ one_pos)
  rw [← upper_neg]
  simp [b,d0]

lemma flap_inter {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (x) :
    x ∈ v.flap 0 ↔ ∀ i : ℕ, x ∈ v.flap (q^i) := by
  refine ⟨fun hx i => v.flap_mono (pow_nonneg q0 i) hx, fun hx => ⟨(hx 0).1, ?_⟩⟩
  rw [max_self]
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1)
    (fun i => by simpa [max_eq_left (pow_nonneg q0 i)] using (hx i).2)

/-- Positive diagonal times a possible central power. -/
def leadD (m k : ℕ) : GL2 v.F := scalar (v.pi ^ k) * diagA (v.pi ^ m)

lemma leadD_mul (m k m' k' : ℕ) :
    v.leadD m k * v.leadD m' k' = v.leadD (m+m') (k+k') := by
  unfold leadD
  rw [mul_assoc, (scalar_commute ..).symm.left_comm, ← mul_assoc, ← map_mul, ← map_mul,
    pow_add, pow_add]

lemma norm_pi_pow_le (m : ℕ) : ‖(v.pi : v.F)‖ ^ m ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (by simpa using v.norm_p_lt_one.le)

lemma leadD_front {m k} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    {x} (hx : x ∈ v.flap r) :
    ∃ y ∈ v.flap (‖(v.pi : v.F)‖ ^ m * r), ∃ z ∈ v.flap 0,
      v.leadD m k * x = y * v.leadD m k * z := by
  obtain ⟨b,hb,z,hz,rfl⟩ := v.flap_clear r0 hx
  let c := (v.pi : v.F)^m * b
  have hc : ‖c‖ ≤ ‖(v.pi : v.F)‖ ^ m * r := by
    rw [show ‖c‖ = _ from norm_mul _ _, norm_pow]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hi := hc.trans ((mul_le_of_le_one_left r0 (v.norm_pi_pow_le _)).trans r1)
  refine ⟨upper c, ⟨v.upper_mem_iw.mpr hi, hc.trans (le_max_left ..)⟩, z,hz,?_⟩
  rw [← mul_assoc]
  refine congrArg (· * z) ?_
  unfold leadD
  rw [mul_assoc, (scalar_commute ..).symm.left_comm]
  congr 1
  ext <;> simp [c,-map_pow]

lemma leadD_back (m k : ℕ) {z} (hz : z ∈ v.flap 0) :
    ∃ w ∈ v.iw, z * v.leadD m k = v.leadD m k * w := by
  let w : GL2 v.F :=
    { z with c := z.c * (v.pi : v.F)^m
             unit := by simpa [(v.flap_zero.mp hz).2] using z.unit }
  obtain ⟨⟨hz,hc⟩,b0⟩ := v.flap_zero.mp hz
  have e : z * v.leadD m k = v.leadD m k * w := by
    unfold leadD
    rw [(scalar_commute ..).symm.left_comm, mul_assoc]
    congr 1
    ext <;> simp [w,b0,mul_comm,-map_pow]
  have dw := congrArg det e
  rw [map_mul, map_mul, mul_comm (det z), mul_right_inj] at dw
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hz
  have l : ‖w.c‖ < 1 := by
    change ‖_ * _‖ < _
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.norm_pi_pow_le _)).trans_lt hc
  exact ⟨w,⟨mem_ballG.mpr ⟨ha,hb,l.le,hd,dw ▸ ht⟩,l⟩,e⟩

end Spot

end OAI.NumberTheory.RankCircuits.LT
