module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Spool
public import OAI.Geometry.Langlands.DilationRecognition
public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
import OAI.NumberTheory.Langlands.EN.World.Optimizer
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.SpoolMotion
import OAI.NumberTheory.Langlands.EN.World.SplitCost
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.WireOps
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pumping with zoom tickets

From `Spool`, encode the pressure optimum by a bounded emitter,
identify the HN score with its pack, probe with clipped intersections
and descend the zoom tickets.
-/

noncomputable section

open OAI.Combinatorics.Langlands OAI.Geometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Arrows

variable [EmAtlasTheorem] [AtlasTheorem]
variable {V : Type} {n : V → ℝ} (L : Loom n) {X : plan.rows}

section

variable {H c : ℝ} {v : Bool → V} (y : (i : Bool) → Sb (L.ar.win (v i) X 0 H))

lemma read_J (a : V) (y : Sb (L.ar.win a X 0 H)) (A : Sb (L.ar.gen X)) :
    (L.world.sun a).J (L.lamp X A).state (L.read a X 0 H y).state =
      rk (y ⊓ L.ar.sp a A 0 H) := by
  rw [← L.world.atlas_j plan L.ratesOK L.n_pos, inf_comm]
  have h := ((L.atlas.sun a).laws L.indicators (L.windows a)).loss A y
  rw [zero_mul, add_zero] at h
  exact h

def readings (c : ℝ) : L.world.Refs (targets v c) (plan.label X).lab :=
  fun i => (L.read (v i) X 0 H (y i)).state

lemma read_fee (c : ℝ) (A : Sb (L.ar.gen X)) :
    -L.world.cost (targets v c) (readings L y c) (L.lamp X A).state =
      L.ar.d X A + (localBill L.ar y c A : EReal) := by
  rw [World.cost, augCost, EReal.neg_sub (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))]
  refine congrArg (fun r : ℝ => L.ar.d X A + (r : EReal)) ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun r => c / 2 * r) (read_J L (v i) (y i) A)


lemma optimizer [RecognitionAPI.{0}] [EmJointTheorem] [FlagLayerTheorem.{0}]
    (hv : (targets v c).Valid L.world.wt) :
    ∃ x : Em L.world.gen (plan.label X), 0 ≤ x ∧
      L.world.minimizer (targets v c) (readings L y c) = x.state ∧
      Best L.ar (localBill L.ar y c) (L.indicators.pack x).toScore := by
  let z := readings L y c
  let r := fun i => L.read (v i) X 0 H (y i)
  have hz : L.world.ClosedRefs (targets v c) (plan.label X) z :=
    fun i => (r i).mem_closedEm
  let x : Em L.world.gen (plan.label X) := L.world.emMin _ hv r
  refine ⟨x, ?_, rfl, ?_⟩
  · have hp (i) : Em.c _ _ 0 ≤ r i :=
      ((L.windows _).lens _ _).anchor_le_read (y i)
    have h := L.world.low_minimizer hv (plan.label X) (.id _) z (fun _ => 0) (fun i => hp i)
    simp only [mul_zero, Finset.sum_const_zero, Low, anchor_zero] at h
    exact h
  let d := L.world.costFlag L.indicators hv hz
  have e : d.degree.hn2 = L.indicators.pack x := by
    apply L.indicators.chart.isometry.injective
    rw [L.indicators.genState_pack]
    exact (L.world.minimizer_eq _ _ hz).symm
  rw [← e, d.degree.hn2_eq (FlagLayerTheorem.degree_hn_l2 d)]
  intro t A
  have eq (U) : d.degree U = L.ar.d X U + (localBill L.ar y c U : EReal) := by
    rw [FlagLayerTheorem.degree_val]
    dsimp only [d]
    rw [World.costFlag_apply, L.indicators.genState_ind]
    exact read_fee ..
  have hb (U) : bill L.ar (localBill L.ar y c) t U = d.degree.net t U := by
    rw [bill, Degree.net, eq, EReal.coe_sub]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  rw [hb, hb, d.degree.net_hn_ge]
  exact d.degree.net_le_profit ..

end

open MeasureTheory in
lemma draw_em [RecognitionAPI.{0}]
    (x : Em L.world.gen (plan.label X)) (hx : 0 ≤ x) (A : Sb (L.ar.gen X)) {s} (hs : 0 ≤ s) :
    rk (x ⊓ dilate s (L.lamp X A)) = draw (L.indicators.pack x).toScore A s := by
  rcases hs.eq_or_lt with e | hs'
  · subst s
    rw [zero_dilate, inf_eq_right.mpr hx, Em.rk_zero, draw, intervalIntegral.integral_same]
  have hx' : Score.constant 0 ≤ (L.indicators.pack x).toScore := by
    change 0 ≤ L.indicators.pack x
    rw [← L.indicators.pack_zero, L.indicators.pack_le_pack]
    exact hx
  rw [← L.indicators.mean_pack, L.indicators.pack_inf, L.indicators.pack_dilate, Loom.lamp,
    L.indicators.pack_read,
    (Score.mean_by_layer (Score.L2.l1 (Score2.l2 _))).2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 s),
    draw, intervalIntegral.integral_of_le hs]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp [Score.ge_scale _ hs', ht.1.not_ge,
      div_le_iff₀ hs', ht.2]
  · intro t ht
    by_cases h : t ≤ 0
    · have hh := hx' t
      rw [Score.ge_constant, ite_eq_left h, top_le_iff] at hh
      simp [Score.ge_scale _ hs', div_le_iff₀ hs', h, hh]
    · have hh : ¬t ≤ s := fun e => ht ⟨lt_of_not_ge h, e⟩
      simp [Score.ge_scale _ hs', div_le_iff₀ hs', h, hh]


lemma read_image (a : V) (X Y : plan.rows)
    (f : ALab.Approx plan.N (plan.label X) (plan.label Y)) (b : ℝ) :
    L.read a X 0 b (L.ar.sp a ((L.ar.gen.map (plan.dual X Y f)).push ⊤) 0 b) =
      (L.read a Y 0 b ⊤).pull (L.rates_loc a) f 0 := by
  rw [(L.flat.strict _).sp_push le_top, L.ar.sp_top]
  let l := (L.windows a).lens 0 b
  unfold Loom.read
  rw [← l.readWire_wire Y ⊤, ← l.readWire_push (plan.wire X)]
  exact (l.readWire_wire X _).symm


lemma sun_read (a) {A : Sb (L.ar.gen X)} {x : Em L.world.gen (plan.label X)}
    {s t : ℝ} (hx : x ≤ dilate s (L.lamp X A)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (L.world.sun a).em (dilate t x) ≤ L.read a X 0 (t*s) (L.ar.sp a A 0 (t*s)) := by
  rw [L.read_sp, shift_zero, sub_zero, ← dilate_dilate _ ht hs]
  exact Emit.solar (BTCone.dilate_mono _ hx) _

variable {K : GField} {p : Nat.Primes} {a : V} {D W : ℝ}

lemma receipt {A : Sb (L.ar.gen (tile K p D).row)}
    (ha : Short (d := L.desk) (K := K) (p := p) (D := D) a A W)
    {x : Em L.world.gen (tile K p D).label} {s t : ℝ}
    (hx : x ≤ dilate s (L.lamp (tile K p D).row A)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∃ q : Em (L.world.loc a) (tile K p W).label,
      Emits _ (q.pull (L.rates_loc a) (prefixRead K p D W) 0).state
        (interp 0 ((L.world.sun a).em (dilate t x)).state u) := by
  obtain ⟨h, hh, ha⟩ := ha
  let u := min 1 (h / (t*s+1))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := min_le_left ..
  let b := u * t * s
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ h := by
    unfold b
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hu.le)
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨u, hu, hu', L.read a (tile K p W).row 0 b ⊤, ?_⟩
  rw [Solar.state_em, ← (L.world.sun a).map_interp_zero,
    Em.state_dilate, interp_zero_left _ hu.le hu', dilate_dilate _ hu.le ht,
    ← Em.state_dilate, ← Solar.state_em]
  refine (sun_read L a hx hs (mul_nonneg hu.le ht)).trans
    (((L.read_le_read ..).mpr ?_).trans_eq (read_image L a (tile K p D).row
      (tile K p W).row (prefixRead K p D W) b))
  rw [← (L.ar.sp_strict a A).pull hb hb',
      ← (L.ar.sp_strict a _).pull hb hb']
  exact Mor.pull_mono _ ha

lemma earns [RecognitionAPI.{0}]
    {G' : Geo kit} [Control G'] [Split G'] {r : Solar (L.world.loc a) G'} (hr : r.Frost)
    {m T c E : ℝ} (hc : 0 < c) (hT : 0 < T)
    (x : Em L.world.gen (plan.label (tile K p D).row)) (hx : 0 ≤ x)
    (hw : W ≤ D)
    (ht : Ticket _ (prefixRead K p D W).toMap
      (r ((L.world.sun a) (dilate c⁻¹ x.state))) m (T / c) (E / c))
    {A} (ha : Short (d := L.desk) (K := K) (p := p) (D := D) a A W) :
    Pays m T (L.indicators.pack x).toScore A E := by
  intro s hs hs'
  let y := x ⊓ dilate s (L.lamp _ A)
  let z := (L.world.sun a).em (dilate c⁻¹ y)
  have hp : 0 ≤ c⁻¹ := by positivity
  have hk : z ≤ Em.c _ _ (c⁻¹ * s) := by
    refine (sun_read L a (x := y) inf_le_right hs hp).trans ?_
    refine ((L.read_le_read ..).mpr le_top).trans_eq ?_
    rw [L.read_top, max_eq_right (by positivity)]
  obtain ⟨u, hu, hu', q, hq⟩ := receipt L ha (x := y) inf_le_right hs hp
  have hb : lon (r.em z).state ≤ area m (T / c) (c⁻¹ * s) + E / c := by
    have hs'' : c⁻¹ * s ≤ T / c := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hs' hp
    refine Ticket.descend_prefix hr (L.rates_loc a) hw (by positivity) hs'' ht (r.em z)
      ?_ ?_ z.state rfl hu hu' q hq
    · rw [Em.le_def, Em.state_c, ← r.map_anchor]
      exact Emit.solar hk _
    change Emits (plan.label (tile K p D).row) (r ((L.world.sun a) (dilate c⁻¹ x.state))) (r.em z).state
    rw [← Em.state_dilate]
    exact Emit.solar (Emit.solar (BTCone.dilate_mono _ (show y ≤ x from inf_le_left)) _) _
  dsimp only [z] at hb
  rw [Solar.state_em, Solar.state_em, Em.state_dilate, r.lon_map,
    (L.world.sun a).lon_map, lon_dilate _ hp] at hb
  rw [← draw_em L x hx A hs]
  refine (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp (hb.trans_eq ?_)
  unfold area
  field_simp


lemma make_ref {m H : ℝ} (hH : 0 < H)
    (z : Win.Track (L.ar.win a X)) (x : Em (L.world.loc a) (plan.label X))
    (hx : 0 ≤ x ∧ x ≤ .c _ _ H ∧ x ≤ L.read a X 0 H (z 0 H) ∧
      ∀ t, 0 ≤ t → t ≤ H → rk (x ⊓ .c _ _ t) = area m H t) :
    ∃ y, L.read a X 0 H y = x ∧ Built z m y := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range (L.read a X 0 H) := by
    rw [L.range_read, max_eq_right hH.le, Em.c_zero]
    exact ⟨hx.1, hx.2.1⟩
  refine ⟨y, rfl, (L.read_le_read ..).mp hx.2.2.1, fun {t} ht ht' => ?_⟩
  rw [L.len_sb, zero_mul, sub_zero, L.read_pull _ _ _ _ le_rfl ht', max_eq_right ht]
  exact hx.2.2.2 _ ht ht'

lemma short_full (hd : L.desk.Law) :
    Short (d := L.desk) (K := K) (p := p) (D := D) a ⊤ D := by
  refine ⟨1, zero_lt_one, ?_⟩
  have e : L.desk.digit K p D p D = ⊤ := by
    refine eq_of_le_of_rk_ge le_top ?_
    rw [Sb.rk_eq, Sb.rk_eq, Length.sb_top, (hd.digits K p).len_digit,
      (hd.digits K p).len_tile, min_self]
  rw [e]


lemma top_dilate (X : plan.rows) {t} (ht : 0 ≤ t) :
    dilate t (L.lamp X ⊤) = .c _ _ t := by
  have e : L.lamp X ⊤ = .c _ _ 1 := L.indicators.lens.read_top X
  apply Em.isometry_state.injective
  rw [e, Em.state_dilate, Em.state_c, Em.state_c, dilate_anchor _ _ _ ht, mul_one]

lemma solve [RecognitionAPI.{0}] [EmJointTheorem] [FlagLayerTheorem.{0}]
    {Cs : (u : V) → Canvas L.desk K p u} {C B : ℝ}
    (hC : 0 ≤ C) (hd : L.desk.Law)
    {q : Query K} {v : Bool → V} {c : ℝ} (hc : 0 < c) (ht : (targets v c).Valid n)
    (hq : q.Ready Cs v B) {y} (h : Thread L Cs a C q v c y) :
    ∃ x : Em L.world.gen (plan.label (tile K p q.D).row),
      (Responds (q.rect Cs v) q.x.mass q.T c (L.indicators.pack x).toScore ∧
        q.PaysAll Cs a C (L.indicators.pack x).toScore) ∧
      Powered (X := (tile K p q.D).row) L y x c q.T (q.full C) := by
  obtain ⟨G', r, hy, _, _, hr, hT⟩ := h
  choose b e hb using fun i =>
    make_ref L (div_pos hq.T_pos hc) (q.rect Cs v i) (y i) (hy i)
  obtain ⟨x, hx, ex, best⟩ := optimizer L b ht
  have e' : (fun i => (y i).state) = readings L b c :=
    funext fun i => congrArg Em.state (e i).symm
  have ee : L.world.minimizer (targets v c) (fun i => (y i).state) = x.state :=
    (congrArg _ e').trans ex
  unfold pullback at hT
  rw [ee] at hT
  have pay : q.PaysAll Cs a C (L.indicators.pack x).toScore :=
    ⟨earns L hr hc hq.T_pos x hx le_rfl hT.1 (short_full L hd),
    fun {W} hm _ ha =>
    earns L hr hc hq.T_pos x hx (hq.lt_of_margin hC hm).le (hT.2 W hm) ha⟩
  refine ⟨x, ⟨⟨b, hb, best⟩, pay⟩, powered hc ht hq.T_pos (fun i => (hy i).1)
    (fun i => (hy i).2.1) (fun i => (hy i).2.2.2) ee ?_⟩
  intro t ht ht'
  rw [← top_dilate _ _ ht]
  exact (draw_em L x hx ⊤ ht).trans_le (pay.full ht ht')

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Arrows

public theorem spoolAPI [RecognitionAPI.{0}] [EmJointTheorem] [FlagLayerTheorem.{0}] :
    SpoolAPI where
  pumps := by
    intro _ _ K p V n L Cs a C B hC hd h q v hv X ready ratio
    obtain ⟨c, hc, -, ht⟩ := valid_small L.n_pos v zero_lt_one
    obtain ⟨y, hy, ray⟩ := h q v hv X ready ratio hc ht
    choose x pays pow using fun j => solve L hC hd hc ht (ready j) (hy j)
    exact ⟨c, hc, (fun j => (L.indicators.pack (x j)).toScore), pays,
      fun j => Powered.step (pow j) (pow (j+1)) hc ht (ray j)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
