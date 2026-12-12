module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SmoothOscillation
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreRate

/-!
# Sweeping ruler readout

*Arithmetic estimates* §G4. Endpoint measurement with test node, per intro of the section.

After fixing a suitably high profile parameter R, we have the same instrument
for all scales K ≥ 1. We apply this along families (A, K, x, y);
even when we don't know the distance is o(log K).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open Vec OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Kinetic

/-! ## Choosing bands -/

variable {I : Type} {l : Filter I} {k : I → ℝ} (hk : Tendsto k l atTop)
variable {c : ℝ} {J : I → Region}

private abbrev radius (k : I → ℝ) (c : ℝ) (i : I) := ⌈c * k i⌉₊

private abbrev rounded (k : I → ℝ) (c : ℝ) (i : I) := Region.radius (radius k c i)

include hk

private lemma rounding (hc : 0 ≤ c) : Rounding l k c (rounded k c) := by
  filter_upwards [hk.eventually (eventually_ge_atTop 0)] with i hi
  simp only [rounded, Region.radius_lo, Region.radius_hi, radius, Int.cast_neg, Int.cast_natCast,
    abs_le]
  have lo := Nat.le_ceil (c * k i)
  have hi := Nat.ceil_lt_add_one (mul_nonneg hc hi)
  constructor <;> constructor <;> linarith

-- Like Bearings.depth_ready, choosing radius constant any sufficiently large real.
private lemma ready {a : Bond} (h : a.delay ≤ c) : ∀ᶠ i in l, a.Ready (k i) (radius k c i) := by
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
  rw [Bond.Ready, max_eq_right hi]
  exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans hi)).trans (Nat.le_ceil _)

private lemma inset (hr : Rounding l k c J) {d : ℝ} (hd : c + 1 ≤ d) :
    ∀ᶠ i in l, J i ≤ rounded k d i := by
  filter_upwards [hr, hk.eventually (eventually_ge_atTop 1)] with i hr hi
  have h : c * k i + 1 ≤ (radius k d i : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    linear_combination hi + (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hi))
  simp only [rounded, Region.le_iff, Region.radius_lo, Region.radius_hi]
  have lo : -(radius k d i : ℝ) ≤ (J i).lo := by linarith only [h, (abs_le.mp hr.1).1]
  have hi : ((J i).hi : ℝ) ≤ radius k d i := by linarith only [h, (abs_le.mp hr.2).2]
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

variable [Digit] {A : I → Arena} {t : Therm} {x y : ∀ i, X (A i) t}

private def margin {A : Arena} (x : X A t) (J : Region) : AmbientSpace A t TwoWire :=
  AmbientSpace.embed t (x.restrict (strip J))

private def miss {A : Arena} (x : X A t) (J : Region) : ℝ :=
  dist x.val (margin x J)

private def gap {A : Arena} (x : X A t) (J : Region) : ℝ :=
  dist (margin x J).length x.length

private lemma Approximates.bill (hx : Approximates l k J x) :
    Tendsto (fun i => k i * miss (x i) (J i)) l (𝓝 0) := by
  obtain ⟨d, hd, C, h⟩ := hx
  have g := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd
  simp only [Real.rpow_one] at g
  have g' := (g.comp hk).const_mul C
  rw [mul_zero] at g'
  have k0 := hk.eventually (eventually_ge_atTop 0)
  refine squeeze_zero' (k0.mono fun i hi => mul_nonneg hi dist_nonneg) ?_ g'
  filter_upwards [h, k0] with i h hi
  exact (mul_le_mul_of_nonneg_left h hi).trans_eq (mul_left_comm ..)

private lemma price (hc : 0 ≤ c) :
    ∃ D : ℝ, ∀ᶠ i in l, StateSpace.Rate.price TwoWire (radius k c i) ≤ D * k i := by
  use 1 + Nat.card TwoWire * (2 * (2 * (c+1) + 1)) * Real.log Digit.val
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
  have := Digit.log_base_pos
  rw [StateSpace.Rate.price, box, width_radial]
  push_cast
  have b : (radius k c i : ℝ) ≤ c * k i + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hc (zero_le_one.trans hi))).le
  linear_combination hi + Nat.card TwoWire * 2 * Real.log Digit.val * (2*b + 3*hi)

section

variable [Kinetic] [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]

private lemma Held.wide (hx : Held l k x) :
    ∀ᶠ d in atTop, Approximates l k (rounded k d) x ∧
      Tendsto (fun i => gap (x i) (rounded k d i)) l (𝓝 0) := by
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hb⟩ := StateSpace.length_rate (ι := TwoWire) a a
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (a.delay : ℝ),
    eventually_ge_atTop (b.delay : ℝ)] with d hd hda hdb
  constructor
  · refine ⟨a.rate * d, mul_pos a.rate_pos hd, 2 * a.amp, ?_⟩
    filter_upwards [hx, ready hk hda] with i hx hn
    refine (StateSpace.close_dist hx hn le_rfl).trans ?_
    rw [Bond.fee, ← mul_assoc, neg_mul, neg_mul, mul_assoc a.rate d]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.le_ceil _) a.rate_pos.le)))
      (mul_nonneg (by norm_num) a.amp_nn)
  · have g : Tendsto (radius k d) l atTop :=
      tendsto_nat_ceil_atTop.comp (hk.const_mul_atTop hd)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (b.tendsto_fee.comp g)
    filter_upwards [hx, ready hk hdb] with i hx hn
    have z : (strip (rounded k d i)).HoldsZero :=
      DigitBand.radial_zero (ι := TwoWire) (radius k d i)
    unfold gap margin
    rw [Real.dist_eq, AmbientSpace.length_embed z.1 z.2]
    exact (hb hx hn le_rfl (radial_mono (by omega))).1

-- Readout needs control not only for wide automatically-good radial bands,
-- but also for *any* band as in the theorem. Use the ambient-stage
-- length Lipschitz constant on a wider band embracing both.
private lemma accurate (hx : Held l k x) (hr : Rounding l k c J)
    (hj : Approximates l k J x) :
    Tendsto (fun i => gap (x i) (J i)) l (𝓝 0) := by
  obtain ⟨d, hd, hcd, g, e⟩ :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop (c+1)).and (hx.wide hk))).exists
  obtain ⟨D, hD⟩ := price hk hd
  have lim := (((hj.bill hk).add (g.bill hk)).const_mul D).add e
  simp only [add_zero, mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [hD, inset hk hr hcd] with i hd' hi
  have z : strip (rounded k d i) ≤ radial (2 * radius k d i + 1) := radial_mono (by omega)
  have j : strip (J i) ≤ strip (rounded k d i) := fun _ => hi
  refine (dist_triangle _ (margin (x i) (rounded k d i)).length _).trans (add_le_add ?_ le_rfl)
  refine (StateSpace.Rate.compare (AmbientSpace.stage_mono (j.trans z) ⟨_, rfl⟩)
    (AmbientSpace.stage_mono z ⟨_, rfl⟩)).trans ?_
  rw [← mul_add, ← mul_assoc]
  exact mul_le_mul hd' (dist_triangle_left _ _ (x i).val) dist_nonneg
    ((StateSpace.Rate.price_nn _).trans hd')

end

/-! ## Shift reading -/

variable {R C D : ℝ}

private def Slides (t : Therm) (R K : ℝ) (B : Region) : Prop :=
  ∀ j ∈ Set.Ico B.lo B.hi, ∀ s ∈ Set.Icc 0 K,
    traceAt t R K s j = traceAt t R K 0 j + dropBy t R * (s / K)

public lemma slides_interior (hR : c * Real.log Digit.val + 2 < R) (hr : Rounding l k c J) :
    ∀ᶠ i in l, ∀ j ∈ Set.Ico (J i).lo (J i).hi, ∀ s ∈ Set.Icc 0 (k i),
      (line j - s) / k i ∈ Set.Ioo (-R) R := by
  have d := Digit.log_base_pos
  filter_upwards [hk.eventually (eventually_ge_atTop (Real.log Digit.val)), hr] with i k1 hr
  have k0 := d.trans_le k1
  intro j hj s hs
  have lo : ((J i).lo : ℝ) ≤ j := by exact_mod_cast hj.1
  have hi : (j : ℝ) ≤ (J i).hi := by exact_mod_cast hj.2.le
  rw [line, Set.mem_Ioo, lt_div_iff₀ k0, div_lt_iff₀ k0]
  constructor
  · linear_combination k i * hR + hs.2 + k1 + Real.log Digit.val * (lo + (abs_le.mp hr.1).1)
  · linear_combination k i * hR + hs.1 + k1 + k0 + Real.log Digit.val * (hi + (abs_le.mp hr.2).2)

private lemma slides (hR : c * Real.log Digit.val + 2 < R) (hr : Rounding l k c J) (t : Therm) :
    ∀ᶠ i in l, Slides t R (k i) (J i) := by
  filter_upwards [slides_interior hk hR hr] with i mid j hj s hs
  have ms := mid _ hj _ hs
  have m0 := mid _ hj _ ⟨le_rfl, hs.1.trans hs.2⟩
  rw [traceAt, traceAt, bar_mid ms.1.le ms.2.le, bar_mid m0.1.le m0.2.le, dropBy]
  ring

omit hk [Digit] in
private lemma perturb {Y : Type*} [MetricSpace Y] [Space Y] (a b x y x' y' : Y) :
    dist (cross a b x y) (cross a b x' y') ≤ dist a b * (dist x x' + dist y y') := by
  rw [Real.dist_eq, cross_add _ _ _ _ x', cross_add a b x' y y']
  rw [add_sub_assoc, add_sub_cancel_left, mul_add, dist_comm y]
  exact (abs_add_le ..).trans (add_le_add (abs_cross_le ..) (abs_cross_le ..))

variable [Kinetic]

omit hk in
private lemma read {A : Arena} [A.FlagInterpolation] [A.Fold]
    {K : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {B : Region} (hs : Slides t R K B) {p : StripMap A t} {f w : X A t}
    (h : Calibrated R K C p f w)
    (x y : X A t)
    (hn : ∀ s ∈ Set.Icc 0 K, dist (w.dial s) x ≤ D * Real.sqrt K) :
    |cross (w.dial 0) (w.dial K) y x - dropBy t R * (x.length - y.length)| ≤
      (C + C) * dist x y +
      (2 * (C + D) * (K * miss y B + K * miss x B) +
        |dropBy t R| * (gap x B + gap y B)) := by
  let F s := p.paint (traceAt t R K s)
  let W s := (w.dial s).val
  have k0 := zero_lt_one.trans_le hK
  have last : K ∈ Set.Icc 0 K := ⟨k0.le, le_rfl⟩
  -- Pay three errors:
  -- 1. replace dial endpoints by the painted profiles: bounded endpoint
  --    error * d(x,y), by CAT.
  -- 2. replace x,y by the band approximations: miss * O(K), by CAT.
  -- 3. exact pairing via uniform shift; pay length gaps.
  rw [← Real.dist_eq]
  refine (dist_triangle _ (cross (F 0) (F K) y.val x.val) _).trans (add_le_add ?_ ?_)
  · rw [cross_symm, cross_symm (F 0), dist_comm x y, mul_comm (C + C)]
    exact (perturb y.val x.val (W 0) (W K) (F 0) (F K)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (h.approximate _) (h.approximate _)) dist_nonneg)
  refine (dist_triangle _ (cross (F 0) (F K) (margin y B) (margin x B)) _).trans (add_le_add ?_ ?_)
  · have ne {s} (hs : s ∈ Set.Icc 0 K) : dist (F s) x.val ≤ (C + D) * K := by
      rw [add_mul]
      refine (dist_triangle_left _ _ (W s)).trans (add_le_add
        ((h.approximate s).trans (le_mul_of_one_le_right hC hK))
        ((hn s hs).trans (mul_le_mul_of_nonneg_left ?_ hD)))
      exact Real.sqrt_le_iff.mpr ⟨k0.le, le_self_pow₀ hK (by decide)⟩
    rw [← mul_add, ← mul_assoc, mul_assoc 2, two_mul]
    refine (perturb ..).trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg dist_nonneg dist_nonneg))
    exact (dist_triangle_right _ _ x.val).trans (add_le_add (ne ⟨le_rfl, k0.le⟩) (ne last))
  · have e : cross (F 0) (F K) (margin y B) (margin x B) =
        dropBy t R * ((margin x B).length - (margin y B).length) := by
      unfold margin
      rw [AmbientSpace.length_embed_sub]
      exact h.palette.readout (h.trace _) (h.trace _) _ _ _ _ fun j hj => by
        rw [hs j hj K last, div_self k0.ne', mul_one]
    rw [e, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_sub_sub_le ..) (abs_nonneg _)

/-! ## Assemble -/

variable [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]

private lemma near (hR : 2 < R) (hx : Held l k x) (hy : Held l k y)
    {w : ∀ i, X (A i) t} (hC : 0 ≤ C)
    (hw : ∀ᶠ i in l, dist (center R (k i)) (w i) ≤ C * Real.sqrt (k i)) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ i in l, ∀ s ∈ Set.Icc 0 (k i),
      dist ((w i).dial s) (x i) ≤ D * Real.sqrt (k i) ∧
      dist ((w i).dial s) (y i) ≤ D * Real.sqrt (k i) := by
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hy⟩ := hy
  obtain ⟨e, he⟩ := center_close hR t
  obtain ⟨g, hg⟩ := StateSpace.dial_close (ι := TwoWire) t.width e 1
  obtain ⟨D, d0, hd⟩ := close_diam (ι := TwoWire) t.width g (a + b)
  refine ⟨C + D, add_nonneg hC d0, ?_⟩
  filter_upwards [hk.eventually (eventually_ge_atTop 1), hw, hx, hy] with i hi hw hx hy s hs
  rw [add_mul]
  have p {z : X (A i) t} (hz : z.Close (a+b) (k i)) :
      dist ((w i).dial s) z ≤ C * √(k i) + D * √(k i) := by
    have sh : |s| ≤ 1 * max 1 (k i) := by rw [abs_of_nonneg hs.1, one_mul, max_eq_right hi]; exact hs.2
    exact (dist_triangle_left _ _ ((center R (k i)).dial s)).trans
      (add_le_add (((StateSpace.isometry_dial s).dist_eq ..).trans_le hw)
        (hd le_rfl hi (hg le_rfl (he hi) sh) hz))
  exact ⟨p (relax hx (a.add_left b)), p (relax hy (a.add_right b))⟩

private lemma available (hx : Held l k x) (hy : Held l k y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ J, Rounding l k c J ∧
      Approximates l k J x ∧ Approximates l k J y ∧ ∃ R, c * Real.log Digit.val + 2 < R := by
  obtain ⟨d, hd, p, q⟩ := ((eventually_ge_atTop 0).and ((hx.wide hk).and (hy.wide hk))).exists
  exact ⟨d, hd, _, rounding hk hd, p.1, q.1, exists_gt _⟩

variable [Arena.Facts]

private lemma test (ht : 0 < t.width) (hx : Held l k x) (hy : Held l k y)
    (hc : 0 ≤ c) (hr : Rounding l k c J)
    (a : Approximates l k J x) (b : Approximates l k J y) (hR : c * Real.log Digit.val + 2 < R) :
    2 < R ∧ ∃ C D, 0 ≤ C ∧ ∀ᶠ i in l,
      let w : X (A i) t := stylus R (k i)
      Calibrated R (k i) C (paletteMap (A i) t) (center R (k i)) w ∧
      (∀ s ∈ Set.Icc 0 (k i),
        dist (w.dial s) (x i) ≤ D * Real.sqrt (k i) ∧ dist (w.dial s) (y i) ≤ D * Real.sqrt (k i)) ∧
      |cross (w.dial 0) (w.dial (k i)) (y i) (x i) -
        dropBy t R * ((x i).length - (y i).length)| ≤ (C + C) * dist (x i) (y i) + 1 := by
  have big : 2 < R := (le_add_of_nonneg_left (mul_nonneg hc Digit.log_base_pos.le)).trans_lt hR
  obtain ⟨C, hC, h⟩ := calibrated big ht
  have hs := slides hk hR hr t
  let w (i : I) : X (A i) t := stylus R (k i)
  have hi := hk.eventually (eventually_ge_atTop 1)
  obtain ⟨D, hD, hn⟩ := near hk big hx hy (w := w) hC (hi.mono fun _ e => (h e).2)
  have err := (((b.bill hk).add (a.bill hk)).const_mul (2 * (C + D))).add
      (((accurate hk hx hr a).add (accurate hk hy hr b)).const_mul |dropBy t R|)
  simp only [add_zero, mul_zero] at err
  refine ⟨big, C, D, hC, ?_⟩
  filter_upwards [hi, hs, hn, err.eventually (ge_mem_nhds zero_lt_one)] with i hi hs hn he
  exact ⟨(h hi).1, hn, (read hi hC hD hs (h hi).1 (x i) (y i) (fun s m => (hn s m).1)).trans
    (add_le_add le_rfl he)⟩

private theorem rules (ht : 0 < t.width) (hx : Held l k x) (hy : Held l k y)
    (hxy : Tendsto (fun i => dist (x i) (y i) / Real.log (k i)) l (𝓝 0)) :
    Rules l k x y := by
  refine ⟨available hk hx hy, ?_⟩
  intro c hc J hr a b R hR
  obtain ⟨big,C,D,-,h⟩ := test hk ht hx hy hc hr a b hR
  have meas : Tendsto (fun i =>
      let w : X (A i) t := stylus R (k i)
      (cross (w.dial 0) (w.dial (k i)) (y i) (x i) -
        dropBy t R * ((x i).length - (y i).length)) / Real.log (k i)) l (𝓝 0) := by
    have biglog : Tendsto (fun i => Real.log (k i)) l atTop := Real.tendsto_log_atTop.comp hk
    have lim := (hxy.const_mul (C + C)).add (tendsto_const_nhds.div_atTop (a := 1) biglog)
    rw [add_zero, mul_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [h, hk.eventually (eventually_ge_atTop 1)] with i h hi
    have hp := Real.log_nonneg hi
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hp, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h.2.2 hp
  refine ⟨big, slides hk hR hr t, ⟨D, h.mono fun _ z => z.2.1⟩, meas, ?_⟩
  have twice := meas.const_mul 2
  rw [mul_zero] at twice
  refine twice.congr' ?_
  filter_upwards [h] with i h
  rw [h.1.tracks.exact, ← mul_div_assoc, mul_sub, ← mul_assoc 2 (dropBy ..)]

omit hk [Digit] [Kinetic] [Arena.Facts] in
private lemma absorb {z η k Δ d : ℝ} (hR : 2 < R)
    (ha : |z - dropBy t R * Δ| ≤ (C + C) * d + 1)
    (hb : 2 * |z| ≤ 9 * (k * η) + C * D) :
    2 * |t.width * Δ| ≤ d ^ 2 + ((2*R+2) * 9) * (k * η) +
      ((2*R+2) * (C * D + 2) + ((2*R+2) * (C+C)) ^ 2) := by
  have h : 0 < 2*R+2 := by linarith
  have hz : |dropBy t R * Δ| ≤ |z| + |z - dropBy t R * Δ| := by
    simpa using abs_sub z (z - dropBy t R * Δ)
  rw [show t.width * Δ = -((2*R+2) * (dropBy t R * Δ)) by rw [dropBy]; field_simp,
    abs_neg, abs_mul, abs_of_pos h]
  linear_combination (2*R+2) * (2*(hz + ha) + hb) + sq_nonneg (d - (2*R+2) * (C+C))

/-- Two readings of a cross: we can afford a
linear-in-distance error in measuring length.
Useful because macroscopic squared distance is itself bounded
by width times length difference in the comparable case. -/
public theorem double_reading [∀ i, (A i).Spry] [FirstVariation]
    (ht : 0 < t.width) (hx : Held l k x) (hy : Held l k y)
    {P : PairGauge} (hP : Matches P) :
    ∃ E F : ℝ, ∀ᶠ i in l, ∀ η, Feather P (x i) (y i) η →
      2 * |t.width * ((x i).length - (y i).length)| ≤
        dist (x i) (y i) ^ 2 + E * (k i * η) + F := by
  obtain ⟨_,hc,_,hr,a,b,R,hR⟩ := available hk hx hy
  obtain ⟨hR,C,D,hC,h⟩ := test hk ht hx hy hc hr a b hR
  refine ⟨(2*R+2) * 9, (2*R+2) * (C*D + 2) + ((2*R+2) * (C+C))^2, ?_⟩
  filter_upwards [h, hk.eventually (eventually_gt_atTop 0)] with i h hk η edge
  exact absorb hR h.2.2 (h.1.crevice hP edge hk hC h.2.1)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open scoped Kinetic

public theorem meshScale_holds [Arena.Facts] [Kinetic] : RulerClaim := by
  intro _ t ht
  exact {
    dyadic := fun _ _ _ => MeshScale.dyadic
    instrument := fun R hR => by
      obtain ⟨C, hc, h⟩ := MeshScale.calibrated hR ht
      exact ⟨C, hc, fun A _ _ => ⟨_, MeshScale.palette A t, fun _ hk => (h hk).1⟩⟩
    use := fun _ _ _ _ _ hk _ _ => MeshScale.rules hk ht
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
