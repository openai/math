module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area

/-!
# Flat fields

§G.2: X and Y tolls using the Gaussian lattice.
§G.7: flat interpolation via heat.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceMetric Filter MeasureTheory SurfaceEnergy Metric Set
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius Cabin

lemma water [Heat.Harbor]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S] {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    (hp : Fleet k p) (hg : Fits k p g) : 0 < g.area.real univ := by
  have := Heat.Harbor.finite (Heat.Harbor.coast hp hg)
  have : Nonempty S := by
    cases k
    · exact ⟨p (0:ℂ)⟩
    · exact ⟨p UpperHalfPlane.I⟩
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos g.area univ_nonempty).ne' (measure_ne_top _ _)

def lMap (α γ : ℝ) : ℂ →L[ℝ] Two :=
  ({ toFun := l α γ
     map_add' := fun z w => by
      ext (_|_) (_|_) : 2 <;> simp [l,mul_add]
     map_smul' := fun r z => by
      ext (_|_) (_|_) : 2 <;> simp [l,Complex.real_smul,mul_left_comm]
    } : ℂ →ₗ[ℝ] Two).toContinuousLinearMap

namespace Tape

/-! ## The homogeneous frame

Upper shear in the frame turned by the flip for the negative polarity.
-/

variable (s : Bool)

def ax : ℝ := if s then 1 else 0
def ay : ℝ := if s then 0 else 1

def turn : Two := if s then 1 else cross

def wave (z : ℂ) : ℂ := if s then z else conj z

def shift (z : ℂ) : Two := upper (wave s z)

def belt (z : ℂ) : Two := shift s z * turn s

def ray : ℂ →L[ℝ] Two := lMap (ax s) (ay s)

lemma wave_norm (z : ℂ) : ‖wave s z‖ = ‖z‖ := by cases s <;> simp [wave]
lemma wave_wave (z : ℂ) : wave s (wave s z) = z := by cases s <;> simp [wave]
lemma wave_add (z w : ℂ) : wave s (z+w) = wave s z + wave s w := by cases s <;> simp [wave]

lemma shift_zero : shift s 0 = 1 := by cases s <;> simp [shift,wave,upper_zero]

lemma shift_add (z w : ℂ) : shift s (z+w) = shift s z * shift s w := by
  simp [shift,wave_add,upper_add]

lemma vet_turn : (turn s).det ≠ 0 := by cases s <;> simp [turn,cross,two_det]
lemma vet_shift (z) : (shift s z).det ≠ 0 := vet_upper _
lemma vet_belt (z) : (belt s z).det ≠ 0 := by simp [belt, vet_shift, vet_turn]

lemma shift_turn (z) : shift s z * turn s = turn s * (1 + ray s z) := by
  change _ = turn s * (1 + l (ax s) (ay s) z)
  cases s <;> ext (_|_) (_|_) : 2 <;>
    simp [shift, upper, turn, wave, ax, ay, cross, twoByTwo, l, Matrix.mul_apply, Matrix.one_apply]

lemma belt_add (z w) : belt s (z+w) = shift s z * belt s w := by
  rw [belt,belt,shift_add,mul_assoc]

lemma vet_inv (z) : ((belt s z)⁻¹).det ≠ 0 := by
  simp [Matrix.det_nonsing_inv, vet_belt]

lemma unbelt (z w) : (belt s z)⁻¹ * belt s w = 1 + ray s (w-z) := by
  nth_rw 1 [← add_sub_cancel z w]
  rw [belt_add,belt,belt,shift_turn s (w-z), ← mul_assoc (shift s z)]
  rw [← mul_assoc, ← belt, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (vet_belt s z)), one_mul]

/-! ## Field on the plane -/

section
variable [Digit] {A : Arena} {t : Therm}

def fore (a b : ComplexState A t Unit) := if s then a else b
def aft (a b : ComplexState A t Unit) := if s then b else a

def strip (a b : ComplexState A t Unit) (z : ℂ) := (pair a b).wire (belt s z)

variable [A.FlagInterpolation] [A.Fold] {a b : ComplexState A t Unit}

section
variable [StateLaws]

lemma cross_pair (a b : ComplexState A t Unit) : (pair a b).wire cross = pair b a := by
  let e := Equiv.swap false true
  rw [show cross = (1 : Two).submatrix e.symm id by ext (_|_) (_|_) <;> rfl, StateSpace.wire_perm,
    pair, StateSpace.creindex_cfamily, pair]
  congr 1
  funext i; cases i <;> rfl

lemma turn_pair (a b : ComplexState A t Unit) :
    (pair a b).wire (turn s) = pair (fore s a b) (aft s a b) := by
  cases s
  · exact cross_pair ..
  · exact StateSpace.wire_one _

lemma graph (a b : ComplexState A t Unit) (z) :
    strip s a b z = (fore s a b).graphValue (aft s a b) (wave s z) := by
  rw [strip,belt,StateSpace.wire_mul (vet_shift _ _) (vet_turn _),turn_pair]; rfl

lemma shift_strip (a b : ComplexState A t Unit) (z w) :
    strip s a b (z+w) = (strip s a b w).wire (shift s z) := by
  rw [strip,belt_add,StateSpace.wire_mul (vet_shift _ _) (vet_belt _ _)]; rfl

lemma zero (a b : ComplexState A t Unit) :
    strip s a b 0 = pair (fore s a b) (aft s a b) := by
  rw [strip,belt,shift_zero,one_mul,turn_pair]

lemma lip (h : Edge a b) : ∃ C, LipschitzWith C (strip s a b) := by
  obtain ⟨B,H⟩ := h.2.2
  have h' : OrbitBound (pair (fore s a b) (aft s a b)) B := by
    cases s
    · exact pair_rev H
    · exact H
  refine ⟨⟨B,H.1⟩, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [← (StateSpace.isometry_wire (vet_shift s (-w))).dist_eq, ← shift_strip, ← shift_strip,
    neg_add_cancel, zero, graph,dist_eq_norm,← neg_add_eq_sub, ← wave_norm s]
  exact (pair_shear h').2 _

lemma uniform (a b : ComplexState A t Unit) : Heat.IsUniform (k := .flat) (strip s a b) := by
  intro (x : ℂ) (y : ℂ)
  let m := y-x
  let n : ComplexState A t Bool ≃ᵢ ComplexState A t Bool := {
    toFun := StateSpace.wire (shift s m)
    invFun := StateSpace.wire (shift s (-m))
    left_inv := fun z => by
      rw [← StateSpace.wire_mul (vet_shift _ _) (vet_shift _ _), ← shift_add,
        neg_add_cancel, shift_zero,StateSpace.wire_one]
    right_inv := fun z => by
      rw [← StateSpace.wire_mul (vet_shift _ _) (vet_shift _ _), ← shift_add,
        add_neg_cancel, shift_zero,StateSpace.wire_one]
    isometry_toFun := StateSpace.isometry_wire (vet_shift _ _)
  }
  refine ⟨IsometryEquiv.addLeft (G := ℂ) m,n,fun z => ?_, StateSpace.wMap_wire (vet_shift s m),
    fun z => shift_strip s a b m z, sub_add_cancel y x⟩
  exact holAt_iff_analyticAt.mpr (analyticAt_const.add analyticAt_id)

end

end

/-! ## Price -/

def track (c : Tile ℂ) (z : ℂ) : ℂ →L[ℝ] Two :=
  (ray s).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv c z)).restrictScalars ℝ)

lemma track_bill (c : Tile ℂ) (D : Dial Two) (z) :
    D.bill (track s c z 1) (track s c z Complex.I) =
      probe D (ax s) (ay s) * QuotientMetricDescent.rate (k := .flat) c z ^ 2 := by
  change D.bill (ray s (1 * deriv c z)) (ray s (Complex.I * deriv c z)) = _ * (1 * ‖deriv c z‖)^2
  rw [one_mul,one_mul,mul_comm (probe ..)]
  exact D.bill_complex (ray s) _

lemma track_deriv (c : Tile ℂ) {z : ℂ} (hz : z ∈ c.source) :
    HasStrictFDerivAt (fun w => (belt s (c z))⁻¹ * belt s (c w)) (track s c z) z := by
  have hc := (holAt_iff_analyticAt.mp (c.hol hz)).hasStrictDerivAt.hasStrictFDerivAt.restrictScalars ℝ
  simp_rw [unbelt]
  exact ((ray s).hasStrictFDerivAt.comp z (hc.sub_const (c z))).const_add _

lemma even [Digit] {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold] [Cabin]
    {a b : ComplexState A t Unit} {B : Form (ComplexState A t Bool)} {D : Dial Two}
    (hB : Appraisal B) (M : GeneralLinearOrbit (pair a b) B D) :
    SymmetricFieldCost (k := .flat) B (strip s a b) (probe D (ax s) (ay s)) := by
  have h0 (c : Tile ℂ) := M.test c.open_source (strip s a b ∘ c) (track s c) (by
    intro z hz
    refine ⟨StateSpace.wire _, _, StateSpace.isometry_wire (vet_inv s (c z)), hB.action (vet_inv _ _),
      ?_, track_deriv s c hz, Eventually.of_forall fun w => ⟨?_,?_⟩⟩
    · exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (vet_belt _ _))
    · change (_ * _ : Two).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (vet_inv _ _) (vet_belt _ _)
    · exact (StateSpace.wire_mul (vet_inv _ _) (vet_belt _ _) _).symm)
  refine ⟨fun c => (h0 c).1, D.positive _ _, fun c => ?_⟩
  exact (h0 c).2.mono fun z hz => hz.cost.trans (track_bill s c D z)

/-! ## Torus monodromy -/

variable (Q : CrossCharts)

lemma deck_add (d : deck Q.p) (z : ℂ) : d.val z = d.val 0 + z := by
  obtain ⟨r,t,h⟩ := Q.periods d
  rw [h z,h]
  abel

local notation "Mat" => Matrix (Bool × Bool) (Bool × Bool)

def label (z : ℂ) : Mat ℝ := realify ((shift s z)⁻¹).transpose

lemma whole (d : deck Q.p) (i j) : label s (d.val 0) i j ∈ (Int.castRingHom ℝ).range := by
  let z := d.val 0
  have h : (wave s z).re ∈ (Int.castRingHom ℝ).range ∧
      (wave s z).im ∈ (Int.castRingHom ℝ).range := by
    obtain ⟨a,b,e⟩ := Q.periods d
    cases s <;> simp [wave,z,e]
  suffices u : ∀ a b, ((shift s z)⁻¹ a b).re ∈ (Int.castRingHom ℝ).range ∧
      ((shift s z)⁻¹ a b).im ∈ (Int.castRingHom ℝ).range by
    rcases i with ⟨a,_|_⟩ <;> rcases j with ⟨b,_|_⟩
    · exact (u b a).1
    · exact neg_mem (u b a).2
    · exact (u b a).2
    · exact (u b a).1
  rintro (_|_) (_|_) <;> rw [shift,upper_inv] <;> simp [upper,h]

def mon (d : deck Q.p) : Mat ℤ := (label s (d.val 0)).map Int.floor

lemma mon_cast (d : deck Q.p) : (mon s Q d).map Int.cast = label s (d.val 0) := by
  ext i j
  obtain ⟨a,h⟩ := whole s Q d i j
  simp [mon,← h]

-- cast check as in IsIntegralRep.intertwine
lemma mon_rep : IsIntegralRep (mon s Q) := by
  let r : Mat ℤ →+* Mat ℝ := (Int.castRingHom ℝ).mapMatrix
  have inj : Function.Injective r := Matrix.map_injective Int.cast_injective
  have e : ∀ d, r (mon s Q d) = _ := mon_cast s Q
  apply IsIntegralRep.mk'
  · apply inj
    rw [map_one,e]
    change label s 0 = _
    simp [label,shift_zero,realify_one]
  · intro d f
    apply inj
    rw [map_mul,e,e,e]
    change label s (d.val (f.val 0)) = _
    rw [deck_add Q d,label,shift_add, Matrix.mul_inv_rev, Matrix.transpose_mul, realify_mul]
    rfl

variable [Digit] {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold]
  {a b : ComplexState A t Unit} [Keel] {g : ConformalMetric Q.S}

lemma house [StateLaws] (hg : Fits .flat Q.p g) (h : Edge a b) :
    StateSpace.House g (mon s Q) (strip s a b) := by
  obtain ⟨C,hC⟩ := lip s h
  refine ⟨mon_rep s Q, fun d z => ?_, span_lip Q.fleet.toModel hg hC⟩
  rw [mon_cast, deck_add Q, shift_strip, StateSpace.wire_eq_label]; rfl

variable [A.Spry] [Cabin]

lemma price (hg : Fits .flat Q.p g) (h : Edge a b)
    {B : Form (ComplexState A t Bool)} {D : Dial Two} (hB : Appraisal B)
    (M : GeneralLinearOrbit (pair a b) B D) :
    StateSpace.price Q.p (strip s a b) = probe D (ax s) (ay s) * g.area.real univ :=
  (hB.price Q.fleet hg (house s Q hg h)).symm.trans ((even s hB M).fee Q.fleet.toModel hg)

lemma fee {P : PairGauge} (hP : Matches P) (hg : Fits .flat Q.p g) (h : Edge a b) :
    StateSpace.price Q.p (strip s a b) = P.M a b (ax s) (ay s) * g.area.real univ := by
  obtain ⟨D,M⟩ := tuneGL tariff h.2.2
  rw [match_M hP h tariff (M.asFormula tariff).bill]
  exact price s Q hg h tariff M

end Tape

/-! ## Interpolating flat fields -/

open Tape Heat OAI.NumberTheory.Transcendence.Schanuel CAT

theorem Flat.of_prerequisites [Cabin] [Keel] [Cross] [HeatPricing] [Stove.{1}] : Flat := by
  obtain ⟨Q⟩ := Cross.torus
  obtain ⟨g,hg⟩ := Keel.gown Q.fleet.toModel
  constructor
  intro R hR
  obtain ⟨C,hC,K⟩ := Stove.homogeneous.{1} R hR
  refine ⟨C^2, pow_pos hC _, ?_⟩
  intro _ A _ _ _ t P hP a b h
  suffices done : ∀ s, StateSpace.Interpolates s (fore s a b) (aft s a b) R
      (C^2 * P.M a b (ax s) (ay s)) 1 from ⟨done true, done false⟩
  intro s f hf hr
  let φ := wave s ∘ f
  have hφ : DiffContOnCl ℂ φ (ball 0 1) := by cases s <;> exact hf
  have hol : ∀ z ∈ ball 0 1, HolAt φ z := fun _ hz =>
    holAt_iff_analyticAt.mpr (hφ.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz))
  have range : MapsTo φ (closedBall 0 1) (closedBall 0 R) := by
    intro z hz
    simpa [φ, mem_closedBall, wave_norm] using hr hz
  obtain ⟨_,hL⟩ := Tape.lip s h
  have ct : Continuous (fun z : Circle => φ z) :=
    hφ.continuousOn_ball.comp_continuous continuous_subtype_val
      (fun z => sphere_subset_closedBall z.2)
  let u : C(Circle, ComplexState A t Bool) := ⟨fun z => strip s a b (φ z), hL.continuous.comp ct⟩
  have r := K (HeatPricing.pad A t Q.fleet hg (mon_rep s Q))
    (StateSpace.House.admissible (house s Q hg h)) (Tape.uniform s a b)
    (0:ℂ) φ hφ.continuousOn_ball hol range u (fun _ => rfl)
  have e : mass (k := .flat) g (StateSpace.tariff A t _) Q.p (strip s a b) =
      P.M a b (ax s) (ay s) := by
    change StateSpace.price Q.p _ / _ = _
    rw [fee s Q hP hg h, mul_div_cancel_right₀ _ (water Q.fleet hg).ne']
  rw [e] at r
  have ep (z) : strip s a b (φ z) = (fore s a b).graphValue (aft s a b) (f z) := by
    rw [graph]; simp [φ,wave_wave]
  refine ⟨u, fun z => ep z, ?_⟩
  rw [← ep,one_mul,dist_comm]
  refine (pow_le_pow_left₀ dist_nonneg r 2).trans ?_
  rw [mul_pow, Real.sq_sqrt ((meterAt hP).psd h _ _)]

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
