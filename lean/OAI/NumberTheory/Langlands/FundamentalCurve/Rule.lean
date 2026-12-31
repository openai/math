module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display Context TopologicalSpace
open _root_.MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {k : Type} [CommRing k]

namespace Marks

variable {X : Type} [TopologicalSpace X] {D : Display k} (M : Marks X D)

/-- Lower order, intrinsically measured in given units against continuous orders. -/
def lower (I : D.Eqn) (x : X) : ℝ≥0∞ :=
  ⨆ a : Pattern X, ⨆ _ : Continuous a, ⨆ _ : I ≤ M.ord a, ENNReal.ofReal (a x)

theorem lower_le_iff {I x r} :
    M.lower I x ≤ r ↔ ∀ a : Pattern X, Continuous a → I ≤ M.ord a →
        ENNReal.ofReal (a x) ≤ r := by
  simp [lower]

theorem le_lower {I} {a : Pattern X} (ca : Continuous a) (i : I ≤ M.ord a) (x) :
    ENNReal.ofReal (a x) ≤ M.lower I x :=
  M.lower_le_iff.mp le_rfl _ ca i

theorem lower_lsc (I) : LowerSemicontinuous (M.lower I) := by
  -- pointwise supremum
  intro x r hr
  simp only [lower, lt_iSup_iff] at hr
  obtain ⟨a,ca,i,h⟩ := hr
  filter_upwards [(ENNReal.continuous_ofReal.comp ca).continuousAt (x := x) |>.eventually
      (eventually_gt_nhds h)] with y hy
  exact lt_of_lt_of_le hy (M.le_lower ca i y)


theorem lower_anti (x) : Antitone (fun I => M.lower I x) :=
  fun _ _ i => M.lower_le_iff.mpr fun _ ca j => M.le_lower ca (i.trans j) x

variable {M}

theorem Classifies.lower_le (h : M.Classifies) (a x) :
    M.lower (M.ord a) x ≤ ENNReal.ofReal (a x) :=
  M.lower_le_iff.mpr fun _ _ i => ENNReal.ofReal_le_ofReal ((h.ord_le_iff.mp i).2 x)

theorem Classifies.lower_ord (h : M.Classifies) {a : Pattern X} (ca : Continuous a) (x) :
    M.lower (M.ord a) x = ENNReal.ofReal (a x) :=
  (h.lower_le _ _).antisymm (M.le_lower ca le_rfl _)

end Marks

namespace Calibration

variable {G : Ground} [G.Places] {F : Frame k G.Z} {sep : Bool}
variable (M : Marks G.Pt (F.oneStage sep)) (N : Marks G.Z (F.twoStage sep))
variable (β : Ultrafilter Nat.Primes) (c : Option Nat.Primes → ℝ)

/-- Reading after diagonal restriction, with changed units. -/
def read (I : (F.twoStage sep).Eqn) (u v : G.Z) (x : G.Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (c (G.place x)) * M.lower (I.restrict (F.restrictDiag sep u v)) x

theorem read_one (I u v x) :
    read M 1 I u v x = M.lower (I.restrict (F.restrictDiag sep u v)) x := by simp [read]


/-- Prime test of `fc:topos:criterion`. We express a lower bound for an ultralimit
of infima as the corresponding strict-threshold condition. -/
def Passes (I : (F.twoStage sep).Eqn) (b : G.Z → ℝ) : Prop :=
  ∀ z, ∀ r : ℝ, r < b z → ∀ᶠ f : G.Far in comap Ground.Far.prime β,
    ENNReal.ofReal (f.duration z * r) ≤ read M c I (z / f.jump) 1 f.pt

/-- The minimum in `fc:topos:minimum`. -/
def low (b : G.Z → ℝ) (x : G.Pt) : ℝ≥0∞ :=
  ⨅ I, ⨅ _ : Passes M β c I b, read M c I 1 1 x

/-- Consequences of the prime-test equivalence. The equivalence itself
(to the operator test on the chart) is stated separately. -/
structure ProbeLaw : Prop where
  pass {b : Pattern G.Z} : Continuous b → Passes M β 1 (N.ord b) b
  contact {b : Pattern G.Z} {I} : Continuous b → Passes M β 1 I b →
    ∀ u v x, G.D b u v x ≤ read M 1 I u v x
  bound {b a : Pattern G.Z} {I} : a.Envelope b → Passes M β 1 I b → I ≤ N.ord a

variable {M N β c}

theorem le_low_iff {b x r} :
    r ≤ low M β c b x ↔ ∀ I, Passes M β c I b → r ≤ read M c I 1 1 x := by
  simp [low]


theorem low_le {b I} (p : Passes M β c I b) (x) :
    low M β c b x ≤ read M c I 1 1 x :=
  le_low_iff.mp le_rfl I p

variable [ContinuousConstSMul G.Z G.Pt]
variable (M N)

/-- Input for calibration on the curve or Y. -/
structure Valid : Prop extends F.PatternLaws sep M N where
  line : M.Unary (F.turnOne sep)
  probe (β : Ultrafilter Nat.Primes) : GoodBeta β → ProbeLaw M N β

variable {M N}

namespace Valid
variable (h : Valid M N)
include h

section
variable [G.IntersectionRules]

theorem restrict_read {u v} {b : Pattern G.Z} (cb : Continuous b)
    (off : u / v ∉ b.carrier) (x) :
    read M 1 (N.ord b) u v x = G.D b u v x := by
  obtain ⟨a,ha⟩ := Ground.IntersectionRules.restrict off
  have ca := Ground.IntersectionRules.continuous off ha cb
  rw [read_one]
  unfold Frame.restrictDiag
  rw [h.transverse off ha, h.line.lower_ord ca, ha.height]

/-- `fc:topos:minimum`. -/
theorem low_eq (g : GoodBeta β) {b : Pattern G.Z} (cb : Continuous b)
    (off : 1 ∉ b.carrier) (x) :
    low M β 1 b x = G.D b 1 1 x := by
  have p := h.probe _ g
  refine le_antisymm ((low_le (p.pass cb) x).trans ?_)
      (le_low_iff.mpr fun _ i => p.contact cb i _ _ _)
  exact (h.restrict_read cb (by simpa using off) x).le

end


/-- `fc:topos:induced`. -/
theorem ord_le_iff (g : GoodBeta β) (a J) :
    N.ord a ≤ J ↔ ∀ b : Pattern G.Z, a.Envelope b →
      ∀ I, Passes M β 1 I b → I ≤ J := by
  have p := h.probe _ g
  refine ⟨fun e _ ab _ i => (p.bound ab i).trans e, ?_⟩
  intro r T x hx
  obtain ⟨b, ab, i⟩ := h.binary.envelope hx
  exact r b ab _ (p.pass ab.cutoff.continuous) T i

end Valid

open TimeGroup

/-- Inputs to the normalization criterion; continuity suffices. -/
structure Ballast (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  nonneg (x) : 0 ≤ φ x
  tsupport : tsupport φ ⊆ Set.Ioo 1 2
  integral : (∫ x, φ x) = 1

def pulse (G : Ground) (φ : ℝ → ℝ) (t : ℝ) (z : G.Z) :=
  φ (Real.log (scale z) / t) / t

/-- Criterion of `fc:topos:scale`. -/
def Normalized (M : Marks G.Pt (F.oneStage sep)) (β : Ultrafilter Nat.Primes)
    (φ : ℝ → ℝ) (c : Option Nat.Primes → ℝ) : Prop :=
  ∀ x, Tendsto (fun t => low M β c (pulse G φ t) x) atTop (𝓝 1)


variable [G.IntersectionRules] [G.CalibrationRules]

theorem Valid.normalized (h : Valid M N) (g : GoodBeta β) {φ} (f : Ballast φ) :
    Normalized M β φ 1 := by
  obtain ⟨B,b,γ⟩ := Ground.CalibrationRules.calibrate (G := G)
      φ f.continuous f.nonneg f.tsupport f.integral
  intro x
  apply (γ x).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨cc, off, e⟩ := b t ht
  rw [← show (B t).height = pulse G φ t from funext e]
  exact (h.low_eq g cc.continuous off x).symm

end Calibration

/-- Consolidated hypotheses for recovery across models of the manuscript. -/
structure Calibrates {G : Ground} [G.Places] [ContinuousConstSMul G.Z G.Pt]
    {F : Frame k G.Z} {sep : Bool} (M : Marks G.Pt (F.oneStage sep))
    (N : Marks G.Z (F.twoStage sep)) : Prop extends Calibration.Valid M N where
  orbit : G.OrbitRules
  intersection : G.IntersectionRules
  calibration : G.CalibrationRules
  zero (x) : G.contact x {1} = 0

class HaveCalibration : Prop extends HaveReadback where
  exists_germ : ∃ β, GoodBeta β
  calibrated
      {k l : Type} [CommRing k] [CommRing l] {G H : Ground} [G.Places] [H.Places]
      [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
      {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep' : Bool}
      {M : Marks G.Pt (F.oneStage sep)} {M' : Marks H.Pt (F'.oneStage sep')}
      {N : Marks G.Z (F.twoStage sep)} {N' : Marks H.Z (F'.twoStage sep')}
      (h : Calibrates M N) (h' : Calibrates M' N')
      (w : CalibrationWitness F F' sep sep') :
      Nonempty (Calibrated w M M' N N')

end OAI.NumberTheory.Langlands.FundamentalCurve
