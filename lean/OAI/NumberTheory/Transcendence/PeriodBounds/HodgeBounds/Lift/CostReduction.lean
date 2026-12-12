module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.WidthCost
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ModeShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModesProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration

/-!
# Bookkeeping and refunds

Scales, changes of unit, tuning tradeoff, application to H,K.
see also the closely parallel ModeEstimates.Drive
(e.g. its tones_fuel corresponds to beats tuning by Schedule;
TemperatureCalibration helper for F.B tending to infinity as there).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric SurfaceEnergy.JetCost Filter _root_.Topology TopologicalSpace

variable {C D : ℝ} {F : ThermalInput} {n : ℕ} {d : F.ι → ℕ+}

section

variable {J K w v : ℝ}

public lemma stake_mono (hw : 0 ≤ w) (le : J ≤ K) : stake J w ≤ stake K w :=
  div_le_div_of_nonneg_right le (by positivity)

public lemma stake_antitone (hw : 0 < w) (le : w ≤ v) (hj : 0 ≤ J) :
    stake J v ≤ stake J w := by
  unfold stake
  gcongr

public lemma stake_replica (J w : ℝ) (n : ℕ) :
    stake J w / (√2)^n = stake (J / 2^n) (w / (√2)^n) := by
  unfold stake
  rw [show (2:ℝ)^n = ((√2)^n)^2 by rw [pow_right_comm, Real.sq_sqrt (by norm_num)]]
  field_simp

public lemma stake_le (hw : 0 < w) (hj : 0 ≤ J) : stake J w ≤ J / w := by
  unfold stake
  exact div_le_div_of_nonneg_left hj hw
    (le_mul_of_one_le_left hw.le (by linarith [Real.two_le_pi]))

end

public lemma schedule_top (F : ThermalInput) : Tendsto F.B F.b.U atTop := by
  have h : Tendsto (fun i => 2^0 * F.B i) F.b.U atTop := (F.sites 0).large
  simpa using h

namespace Scale

variable (s : Scale F)
include s

public lemma scales {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => lambda n (F.B i) * d i) F.b.U (𝓝 w)) :
    Sized (waters F).thermalScale d ∧ reach F n d = w := by
  have t : Tendsto (fun i => (waters F).thermalScale.temp i * d i) F.b.U (𝓝 (w*(√2)^n)) :=
    (h.mul_const _).congr fun i => by
      rw [lambda_eq, ← F.step, ← s.charge, div_mul_eq_mul_div,
        div_mul_cancel₀ _ (by positivity)]
      rfl
  exact ⟨Sized.of_tendsto (by positivity) t, (div_eq_iff (by positivity)).2 (widthOf_eq t)⟩

public lemma band {a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ i in F.b.U, lambda n (F.B i) * d i ∈ Set.Icc a b) :
    reach F n d ∈ Set.Icc a b ∧
    Tendsto (fun i => lambda n (F.B i) * d i) F.b.U (𝓝 (reach F n d)) ∧
    Sized (waters F).thermalScale d := by
  obtain ⟨w, hw, t⟩ := isCompact_Icc.ultrafilter_le_nhds
    (F.b.U.map (fun i => lambda n (F.B i) * (d i : ℝ))) (le_principal_iff.mpr h)
  obtain ⟨p,rfl⟩ := s.scales (ha.trans_le hw.1) t
  exact ⟨hw,t,p⟩

lemma tuned {η : ℝ} (he : 0 < η) (h : Tuned F η n d) :
    InBand F η n d ∧ Sized (waters F).thermalScale d := by
  have pos := mul_pos he (Real.sqrt_pos_of_pos (Real.log_pos s.k))
  obtain ⟨mem,t,sz⟩ := s.band pos h
  exact ⟨⟨pos.trans_le mem.1, t, mem⟩, sz⟩

lemma beats_tuned {η : ℝ} (he : 0 < η) : Tuned F η n (beats F η n) :=
  ((schedule_top F).eventually (tones_schedule F.k η s.k he n).bound).mono fun _ h =>
    ⟨h.1, h.2.le.trans (by norm_num; exact (mul_assoc ..).symm.le)⟩

end Scale

variable {η : ℝ}

section

variable {M k w ℓ t : ℝ}

lemma thrift (hk : 1 < k) (he : 0 < η) (hm : 0 ≤ M)
    (lo : η * √(Real.log k) ≤ w) (hi : w ≤ 2 * η * √(Real.log k)) :
    Thrift M k η w := by
  have k0 := zero_lt_one.trans hk
  have p := Real.log_pos hk
  have sp := signal_pos hk 0
  have hw : 0 < w := lt_of_lt_of_le (by positivity) lo
  have scale {u : ℝ} (hu : 0 ≤ u) : u / w / signal k 0 ≤ u / (η * k * Real.log k) := by
    rw [← div_mul_eq_div_div]
    apply div_le_div_of_nonneg_left hu (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right lo sp.le)
    rw [signal_zero, mul_mul_mul_comm η, Real.mul_self_sqrt p.le]
  refine ⟨?_, fun hj => by unfold stake; positivity,
    by unfold changeFee; positivity, ?_, ?_, fun le hj =>
      ⟨stake_antitone hw le hj, mul_le_mul_of_nonneg_left le (by positivity)⟩⟩
  · intro J E hE bound
    have pos : 0 ≤ E * k * Real.log k := by positivity
    refine (div_le_div_of_nonneg_right
      ((stake_mono hw.le bound).trans (stake_le hw pos)) sp.le).trans ?_
    exact (scale pos).trans (le_of_eq (by field_simp))
  · rw [div_le_iff₀ sp, changeFee, signal_zero]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ M / 8 * k)).trans
      (le_of_eq (by ring))
  · intro u hu J
    refine ⟨?_, scale hu, fun h => (scale hu).trans ?_⟩
    · rw [stake, stake, add_div, add_sub_cancel_left]
      exact stake_le hw hu
    exact le_trans (div_le_div_of_nonneg_right h (by positivity)) (le_of_eq (by field_simp))

lemma receipt (hk : 1 < k) (he : 0 < η) (hw : 0 < w) (hm : 4 ≤ M)
    (budget : Thrift M k η w)
    (nn : 0 ≤ ℓ) (fee : 0 ≤ t)
    (bill : ℓ / (√2)^n ≤ stake (t / 2^n) w + changeFee M k w) :
    Receipt M k η n w ℓ t := by
  have major {E : ℝ} (hE : 0 ≤ E) (bound : t / 2^n ≤ E * k * Real.log k) :
      ℓ / signal k n ≤ E / η + (M / 4) * η := by
    rw [signal_replica, div_mul_eq_div_div]
    refine (div_le_div_of_nonneg_right bill (signal_pos hk 0).le).trans ?_
    rw [add_div]
    exact add_le_add (budget.stake_bound hE bound) budget.change_bound
  refine ⟨nn,bill,fun h => bill.trans (add_le_add (stake_mono hw.le h) le_rfl),
    fee,budget,major,?_⟩
  intro δ h cost
  have hp := he.trans_le h
  have mp : 0 ≤ M := by linarith
  rw [uMac, mul_div_left_comm, mul_comm, ← div_le_iff₀ (signal_pos hk n)]
  rw [← div_le_iff₀' (by positivity), ← mul_assoc] at cost
  refine (major (by positivity : 0 ≤ δ * η) cost).trans ?_
  rw [mul_div_cancel_right₀ _ he.ne']
  calc
    _ ≤ (M/4) * δ + (M/4) * δ := add_le_add
      (le_mul_of_one_le_left hp.le (by linarith)) (mul_le_mul_of_nonneg_left h (by positivity))
    _ = M * δ / 2 := by ring
    _ ≤ _ := by
      gcongr
      rw [Real.sqrt_le_iff]
      norm_num

end

lemma draft_one (C D) : 1 ≤ draft C D := by
  unfold draft
  linarith [abs_nonneg C, abs_nonneg D]

lemma tariff_four (C D) : 4 ≤ tariff C D := by
  unfold tariff
  exact le_trans (by norm_num : (4:ℝ) ≤ 8 * 2048 * 1 * 1)
    (mul_le_mul (mul_le_mul_of_nonneg_left (draft_one C D) (by norm_num))
      (le_add_of_nonneg_right (abs_nonneg _)) zero_le_one
      (mul_nonneg (by norm_num) (zero_le_one.trans (draft_one C D))))

lemma costEstimate_pos (C D) : 0 < tariff C D := lt_of_lt_of_le (by norm_num) (tariff_four ..)

lemma area [Leadline] {Ω : Opens ℂ} {a b : ℂ}
      (e : Edges Ω a b C F.k) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (a,b), Seaway Ω z.1 z.2 (depth C D F.k) :=
  Leadline.stable (Leadline.edge e F.k_one le_rfl)
    (mul_lt_mul_of_pos_right (by unfold draft; linarith [le_abs_self C, abs_nonneg D]) F.k_pos)

lemma scale : |-D*F.k| ≤ depth C D F.k := by
  rw [abs_mul, abs_neg, abs_of_pos F.k_pos]
  exact mul_le_mul_of_nonneg_right (by unfold draft; linarith [abs_nonneg C]) F.k_pos.le

lemma writes [Leadline] {t : ℕ+} (mill : Mill F (depth C D F.k) d (extended t d))
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      (cof : (Ω : Set ℂ)ᶜ.Finite)
      {r : Roof p} {x y : r.T}
      (edge : Edges Ω (r.b x) (r.b y) C F.k)
      (tw : Twins Ω (r.b x) (r.b y) (-D*F.k))
      {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d}
      (h : Written F.C.mood X r x y (fun i => d i) t ρ A) :
    ∃ T : SurfaceEnergy.JetCost.TransferMatrix X.post d (extended t d),
      CrossingLog r x y (-D*F.k) (depth C D F.k) ρ A T := by
  obtain ⟨b,n,u,v,ux,vy,map⟩ := h
  obtain ⟨s,hs,w⟩ := eventually_iff_exists_mem.mp map
  choose V vf ve f g hw using w
  classical
  let T : TransferMatrix X.post d (extended t d) :=
    fun i => if hi : i ∈ s then
      passageJet r (u i) (v i) (d i) (extended t d i) (f i hi) (g i hi) (-D*F.k) else 0
  refine ⟨T,cof,mill,tw,scale,b,u,v,ux,vy,?_⟩
  have c := continuous_subtype_val.comp r.b_hol.continuous
  have ev := ((c.continuousAt.tendsto.comp ux).prodMk_nhds
    (c.continuousAt.tendsto.comp vy)).eventually (area (D := D) edge)
  filter_upwards [eventually_mem_set.mpr hs, ev] with i hi path
  obtain ⟨nz,safe⟩ := Leadline.safe n path.one path.span
  exact ⟨path, V i hi, vf i hi, ve i hi, f i hi, g i hi, _, safe, (hw i hi).1,
    (hw i hi).2.trans ((Leadline.water r).pilot _ _ _ nz), dite_eq_left hi⟩

lemma book [Leadline] (s : Scale F) (he : 0 < η) (hd : Tuned F η n d) (t : ℕ+)
    (small : (t : ℝ) ≤ C) :
    Booked C D F η n t d := by
  obtain ⟨band,left⟩ := s.tuned he hd
  have limit : Tendsto (fun i => lambda n (F.B i) * extended t d i) F.b.U
      (𝓝 (t * reach F n d)) :=
    (band.tends.const_mul _).congr fun i => by
      rw [mul_left_comm, extended, PNat.mul_coe, Nat.cast_mul]
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr t.pos
  obtain ⟨right,xt⟩ := s.scales (mul_pos pt band.pos) limit
  have dg : 1 ≤ depth C D F.k := one_le_mul_of_one_le_of_one_le (draft_one ..) F.k_one
  have dg0 := zero_le_one.trans dg
  have ratio : broad F (extended t d) / broad F d = t := by
    rw [reach, reach, ← mul_div_assoc] at xt
    exact (div_eq_iff left.pos.ne').2 ((div_left_inj' (by positivity)).mp xt)
  have free : 0 ≤ duty (depth C D F.k) (broad F (extended t d)) :=
    mul_nonneg (mul_nonneg (by norm_num) dg0) right.pos.le
  have change : 2 * duty (depth C D F.k) (broad F (extended t d)) / (√2)^n ≤
      changeFee (tariff C D) F.k (reach F n d) := by
    calc
      _ = 2048 * depth C D F.k * reach F n (extended t d) := by
        unfold duty reach broad
        ring
      _ ≤ 2048 * depth C D F.k * ((1+|C|) * reach F n d) := by
        rw [xt]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self C]) band.pos.le) (by positivity)
      _ = _ := by unfold changeFee tariff depth; ring
  have mill : Mill F (depth C D F.k) d (extended t d) :=
    ⟨dg,left,right,.of_forall fun _ => Nat.le_mul_of_pos_left _ t.pos⟩
  refine ⟨mill,band,limit,ratio,scale,⟨free,change⟩,?_,area,writes mill⟩
  intro l p J b
  have pp : t * p / (√2)^n ≤ stake (J / 2^n) (reach F n d) := by
    rw [← ratio, reach, ← stake_replica]
    exact div_le_div_of_nonneg_right b.principal (by positivity)
  refine ⟨receipt s.k he band.pos (tariff_four ..)
    (thrift s.k he (costEstimate_pos C D).le band.mem.1 band.mem.2)
    b.nonneg b.fee_nonneg ?_, pp⟩
  refine (div_le_div_of_nonneg_right b.cost (by positivity)).trans ?_
  rw [ratio, add_div]
  exact add_le_add pp change

public theorem Broker.of_prerequisites [Leadline] : Broker where
  pos := costEstimate_pos
  book _ _ _ s _ he _ _ hd := Lift.book s he hd

lemma refund [Broker] [Piermaster] [Purser] [InterpolationSystem] :
    Refund C D (tariff C D) := by
  constructor
  intro _ s _ he _ _ hd _ _ _ _ _ cof _ _ _ edge tw t ht small _ _ _ h
  have b := Broker.book C D s he hd ⟨t,ht⟩ small
  obtain ⟨T,log⟩ := b.writes cof edge tw h
  have split := Purser.split (Piermaster.waybill log)
  exact ⟨split.easy, fun host _ _ ha hb _ _ hf hg => (b.convert_bill (split.bound host ha hb hf hg)).1,
    fun host _ _ ha hb _ _ hf hg => (b.convert_bill (split.aid host ha hb hf hg)).1⟩

lemma slow {I : Type} {F : Filter I} {k E : I → ℝ} (hk : Tendsto k F atTop)
      (he : Tendsto E F (𝓝 0)) :
    ∃ η : I → ℝ, (∀ i, η i ∈ Set.Ioc 0 1) ∧ Tendsto η F (𝓝 0) ∧
      Tendsto (fun i => E i / η i) F (𝓝 0) := by
  let u := fun i => √|E i| + (max (k i) 1)⁻¹
  have p i : 0 < u i := by unfold u; positivity
  have t : Tendsto (fun i => √|E i|) F (𝓝 0) := by simpa using he.abs.sqrt
  have v : Tendsto u F (𝓝 0) := by
    simpa using t.add ((tendsto_atTop_mono (fun i => le_max_left (k i) 1) hk).inv_tendsto_atTop)
  refine ⟨fun i => min (u i) 1, fun i => ⟨lt_min (p i) zero_lt_one, min_le_right ..⟩,
    by simpa using v.min (tendsto_const_nhds (x := 1)), squeeze_zero_norm' ?_ t⟩
  filter_upwards [v.eventually (ge_mem_nhds zero_lt_one)] with i hi
  rw [min_eq_left hi, Real.norm_eq_abs, abs_div, abs_of_pos (p i), div_le_iff₀ (p i)]
  unfold u
  rw [mul_add, Real.mul_self_sqrt (abs_nonneg _)]
  exact le_add_of_nonneg_right (by positivity)

public theorem Rebate.of_prerequisites [Broker] [Piermaster] [Purser] : Rebate where
  refund C D := ⟨_, Broker.pos C D, Lift.refund⟩
  beats_tuned s _ he _ := s.beats_tuned he
  width s _ he _ _ hd := (s.tuned he hd).1
  slow := Lift.slow
  dies {I F E η} hη hr M ε he := by
    have t : Tendsto (fun i => E i / η i + (M/4)*(η i)) F (𝓝 0) := by
      simpa using hr.add (hη.const_mul (M/4))
    filter_upwards [t.eventually (gt_mem_nhds he)] with i hi k _ _ _ n hk bound receipt
    rw [abs_of_nonneg (div_nonneg receipt.nonneg (signal_pos hk n).le)]
    refine (receipt.signal_bound ?_ bound).trans_lt hi
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
      ((div_nonneg receipt.fee (by positivity)).trans bound) (Real.log_pos hk))
      (zero_lt_one.trans hk)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
