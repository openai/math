module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune

/-!
# The nominal mass costs boundedly many units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Filter Topology

variable {I : Type*} {U : UFrame I}

namespace Chip
variable (x : Chip) (m : Micro)

lemma gain_side : 1 ≤ m.gain * x.side m := by
  have h : m.smoothBlur ≤ x.side m := by
    refine le_trans ?_ (x.side_lower m)
    rw [← log_le_iff_le_exp (Micro.smoothBlur_pos _)]
    refine (Speed.log_dyad_le _).trans (neg_le_neg ?_)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)
  unfold Micro.gain
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),one_mul]
  exact h.trans (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity)))

lemma amp_lo : m.lg⁻¹ ≤ x.amp m := by
  rw [← Real.rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le m.lg_gt.le (neg_le_neg x.expo_max)

lemma amp_le_one : x.amp m ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos m.lg_gt.le (neg_nonpos.mpr x.expo_pos.le)

lemma speed_lo : 1 ≤ x.speed m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (x.amp_lo m) (sq_nonneg m.M))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  unfold Micro.lg
  nlinarith [log_le_sub_one_of_pos m.M_pos,sq_nonneg (m.M-1/2)]



lemma smooth_lo : (m.lg ^ 25)⁻¹ ≤ √(m.wt (x.smoothW m)) := by
  rw [le_sqrt (by positivity) (by positivity)]
  refine le_trans ?_ (m.le_wt (x.smoothW_pos m))
  rw [smoothW,rpow_neg m.lg_pos.le,show (50:ℝ) = ↑(50:ℕ) by norm_num,rpow_natCast,
    inv_pow,← pow_mul]
  exact le_div_self (by positivity) (by positivity) (x.amp_le_one m)

lemma scan_lo (q : Gears) : q.lam m / m.lg ^ 26 ≤ q.scan x m := by
  rw [div_eq_mul_inv,pow_succ, mul_comm, mul_inv_rev]
  unfold Gears.scan
  gcongr
  · exact x.amp_lo m
  · exact x.smooth_lo m

end Chip

lemma BigMicro.density_high {m : I → Micro} (hm : BigMicro U m) (q : Gears) (x : Chip) :
    ∀ᶠ i in U.f, 1 ≤ q.density x (m i) * q.mu x (m i) := by
  obtain ⟨c,hc,h⟩ := q.lam_bdd
  filter_upwards [((tendsto_exp_div_pow_atTop 26).comp hm.lg).eventually
    (eventually_ge_atTop (√(2*π)/c))] with i hi
  generalize e : m i = a
  change _ ≤ exp (m i).lg / (m i).lg ^ 26 at hi
  rw [e, show exp a.lg = a.M from exp_log a.M_pos,div_le_iff₀ hc, div_mul_eq_mul_div, mul_div_assoc] at hi
  rw [Gears.density, Gears.mu,mul_mul_mul_comm, inv_mul_cancel₀ (by positivity),
    one_mul, ← mul_pow, div_mul_eq_mul_div]
  apply one_le_pow₀
  rw [le_div_iff₀ (by positivity), one_mul,mul_assoc (a.M*a.gain),mul_mul_mul_comm]
  refine (hi.trans ?_).trans (le_mul_of_one_le_right (by positivity) (x.gain_side a))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_right (h a).1 (by positivity)).trans (x.scan_lo a q)

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace Schedule

variable (s : Schedule c) (q : Gears)

def brake (b : Badge) : ℝ := min 1 (s.ratio b / q.haar)

lemma brake_pos (b : Badge) : 0 < s.brake q b := by unfold brake; positivity

positivity_by brake _ _ _ using brake_pos

lemma brake_le (b : Badge) (x : Chip) (m : Micro) (d : ℕ) :
    s.brake q b ≤ q.boost d (s.ratio b) x m := by
  have hmu : q.mu x m ≤ q.haar := by
    unfold Gears.mu
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ (by positivity)
      (x.side_le_one m)
  unfold Gears.boost brake
  apply (min_le_right ..).trans
  rw [← mul_one_div (s.ratio b)]
  gcongr
  exact one_le_pow₀ (x.speed_lo m)

variable (A : Badges) (x : Badge → Chip) (m : Badge → Micro)

lemma unit_lo_slot (h : ∀ b ∈ A, 1 ≤ q.density (x b) (m b) * q.mu (x b) (m b)) :
    ∏ b ∈ A, (s.brake q b * (m b).mass) ≤ q.unit c.totalDim A s.ratio x m := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨b,hb,_,e⟩ := q.exists_unit_eq c.totalDim s.ratio x m hA
  rw [e,Finset.prod_mul_distrib]
  apply mul_le_mul _ _ (by positivity) ((q.boost_pos _ _ _ (by positivity)).le)
  · refine le_trans ?_ (s.brake_le ..)
    rw [← Finset.mul_prod_erase _ _ hb]
    apply mul_le_of_le_one_right (by positivity)
    exact Finset.prod_le_one₀ (fun _ _ => by positivity) (fun _ _ => min_le_left _ _)
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun b hb => ?_)
    rw [Gears.cost,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (h b hb)


lemma unit_lo (h : ∀ b ∈ A, 1 ≤ q.density (x b) (m b) * q.mu (x b) (m b)) :
    ∏ b ∈ A, s.brake q b ≤ A.unit q s x m / A.mass m := by
  rw [le_div_iff₀ (by positivity),Badges.mass, ← Finset.prod_mul_distrib,
    ← Finset.prod_fiberwise_of_maps_to (g := Badge.slot) (t := A.slots)
      (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  have e : {b ∈ A | b.slot = i} = A.atSlot i := by simp [Badges.atSlot,Badges.onSlots]
  rw [e]
  exact s.unit_lo_slot q _ x m (fun b hb => h b (Finset.mem_filter.mp hb).1)

variable {A} {u : I → Schedule c} {s}

lemma Limit.brake (h : Limit U A u s) (b : Badge) (hb : b ∈ A) :
    Tendsto (fun i => (u i).brake q b) U.f (𝓝 (s.brake q b)) := by
  refine tendsto_const_nhds.min (Tendsto.div_const ?_ _)
  unfold ratio
  apply Tendsto.mul
  · unfold ClockData.vol
    exact tendsto_finsetProd _ fun l _ =>
      ((tendsto_pi_nhds.mp (h.reference b hb)) l).rexp.pow _
  · unfold ClockData.speed ClockData.len
    refine tendsto_finsetProd _ fun j _ => ?_
    exact (((tendsto_pi_nhds.mp (h.color b hb)) _).rexp.inv₀ (exp_pos _).ne').pow _

end Schedule

namespace Station.Valid
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

lemma mass_le (hr : r.Valid U A) (q : Gears) :
    ∃ c : ℝ, ∀ᶠ i in U.f, ∀ P : Reserve,
      P.mass A (r.micro i) * (r.s i).weight A ≤
        c * P.unit A q (r.s i) r.x (r.micro i) := by
  let f (s : Schedule S.clock) := s.weight A / ∏ b ∈ A, s.brake q b
  have hf : Tendsto (fun i => f (r.s i)) U.f (𝓝 (f r.s0)) := by
    apply Tendsto.div
    · exact (tendsto_finsetSum _ (fun b hb => hr.s.score b hb)).neg.rexp
    · exact tendsto_finsetProd _ (fun b hb => hr.s.brake q b hb)
    · exact ne_of_gt (by positivity)
  have hd : ∀ᶠ i in U.f, ∀ b ∈ A, 1 ≤ q.density (r.x b) (r.micro i b) * q.mu (r.x b) (r.micro i b) := by
    rw [eventually_all_finset]
    exact fun b hb => (hr.flight.big b hb).density_high ..
  let c := f r.s0 + 1
  have hc : 0 < c := by unfold c f; positivity
  refine ⟨c, ?_⟩
  filter_upwards [hd,hf.eventually (ge_mem_nhds (lt_add_one (f r.s0)))] with i hi he P
  have e : (r.s i).weight A ≤ c * ∏ b ∈ A, (r.s i).brake q b :=
    (div_le_iff₀ (by positivity)).mp he
  rw [Reserve.unit,mul_comm (P.mass ..),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e.trans
    (mul_le_mul_of_nonneg_left ((r.s i).unit_lo q A _ _ hi) hc.le)) (by positivity)

end Station.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
