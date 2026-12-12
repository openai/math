module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowSplitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance

/-!
# Heating rows controls column energies

*Arithmetic estimates* §G5. Vertical energy bound speaks about a *vertical field*; in
this module, first treat that field abstractly. We need its Lipschitz and
energy bounds preserved when the rows evolve horizontally. A handy
general principle: if a binary relation is closed and stable under W
centers, it's stable under heat. We'll apply this to relations like
distance, defects and vertical field budgets. See also C10 development
(incl unary and functorial analogues).

Then the square argument identifies the vertical energy with a combination
of the two column energies. For two rows build a pattern by combining and
regrouping as columns, then taking the vertical disk field. For rows
factoring into pairs, with columns in the Arc domain, this encodes
the column energies in the vertical budget. More generally it's
still defined on arbitrary rows. And a budget bound on rows (even a bound
to start with on factored rows) induces the same bound on points further
along row disk fields, because the vertical field transforms by a commuting
action. The W stability then allows passing directly to heat limits.
Apply splitting there to read back column energies.

Thus we get comparison even on the Arc domain, in particular on clamped
pairs. `HeatingClaim` on the latter follows via clamping estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy Heat OAI.NumberTheory.Transcendence.Schanuel CAT Filter MeasureTheory
open scoped Topology UpperHalfPlane NNReal MatrixGroups
open scoped Kinetic Stoker

/-! ## Binary relations under heat -/

section Stable

universe u

variable {k : Kind} {X : Type u} [MetricSpace X] [WSpace X]

private lemma center_dist {L : ℝ} {a b : C(Circle,X)} (h : ∀ z, dist (a z) (b z) ≤ L) :
    dist (wCenter a) (wCenter b) ≤ L := by
  refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul]
  exact (ContinuousMap.dist_le (dist_nonneg.trans (h 1))).2 h

/-- Closed W-stable relations are heat-stable. -/
lemma flow_rel [DiskWalkLaws.{u}] [DiskSpace X]
    {f g : k.Plane → X} (hf : Lit f) (hg : Lit g) (R : X → X → Prop)
    (closed : IsClosed {p : X × X | R p.1 p.2})
    (center : ∀ a b : C(Circle,X), (∀ z, R (a z) (b z)) → R (wCenter a) (wCenter b))
    (h : ∀ z, R (f z) (g z)) {d : ℝ} (hd : 0 ≤ d) (x : k.Plane) :
    R (flow f d x) (flow g d x) := by
  have F := DiskWalkLaws.facts k X
  have walk_ok {r} (hr : 0 < r) (n : ℕ) :
      Continuous (walk r n f) ∧ Continuous (walk r n g) ∧
      ∀ z, R (walk r n f z) (walk r n g z) := by
    induction n with
    | zero => exact ⟨hf.continuous,hg.continuous,h⟩
    | succ n ih =>
      simp only [walk, Function.iterate_succ_apply'] at ih ⊢
      refine ⟨F.hop_cont ih.1 hr, F.hop_cont ih.2.1 hr, fun z => ?_⟩
      obtain ⟨c,hc⟩ := DiskWalkLaws.rim.{u} z hr
      have ct : Continuous fun y : Circle => c y :=
        c.continuousOn.comp_continuous continuous_subtype_val fun y =>
          hc.sub (Metric.sphere_subset_closedBall y.property)
      rw [F.hop_center ih.1 hr hc ⟨_,ih.1.comp ct⟩ (fun _ => rfl),
        F.hop_center ih.2.1 hr hc ⟨_,ih.2.1.comp ct⟩ (fun _ => rfl)]
      exact center _ _ fun _ => ih.2.2 _
  exact closed.mem_of_tendsto ((hf.tendsto hd x).prodMk_nhds (hg.tendsto hd x))
    (.of_forall fun n => (walk_ok (DiskWalkLaws.pace_pos.{u} hd n) n).2.2 x)

end Stable

/-! ## Row metric and defect comparisons -/

section

open Vec

variable [Digit] [Stoker] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
variable {x y : Row A}

local notation "J" => ComplexState A Therm.unit Bool

/-- A heat-stable relation on row fields transmits to a relation on heated pairs. -/
lemma heated_rel {k : ℝ} (hk : 1 ≤ k) (hx : Arc x.1 x.2) (hy : Arc y.1 y.2)
    (R : J → J → Prop) (closed : IsClosed {p : J × J | R p.1 p.2})
    (center : ∀ a b : C(Circle,J), (∀ z, R (a z) (b z)) → R (wCenter a) (wCenter b))
    (initial : ∀ z, R (pairDisk x.1 x.2 z) (pairDisk y.1 y.2 z)) :
    R (pair (heated k x).1 (heated k x).2) (pair (heated k y).1 (heated k y).2) := by
  rw [← Mission.facts.pair_I, ← Mission.facts.pair_I (heated k y).1,
    ← (identifies hk hx).2.2, ← (identifies hk hy).2.2]
  exact flow_rel (pair_lit hx) (pair_lit hy) R closed center initial (warm_time hk) _

lemma heated_dist {k : ℝ} (hk : 1 ≤ k) (hx : Arc x.1 x.2) (hy : Arc y.1 y.2) :
    dist (heated k x).1 (heated k y).1 ^ 2 + dist (heated k x).2 (heated k y).2 ^ 2 ≤
      dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  rw [← Laws.domains.dist_pair, ← Laws.domains.dist_pair]
  apply pow_le_pow_left₀ dist_nonneg
  refine heated_rel hk hx hy (fun a b => dist a b ≤ _) ?_ (fun _ _ => center_dist) ?_
  · exact isClosed_le (continuous_fst.dist continuous_snd) continuous_const
  · intro z
    rw [pairDisk, pairDisk, (StateSpace.isometry_wire (det_wireRot _)).dist_eq]

omit [A.Spry] in
lemma pair_Ds {s : ℝ} (hs : 0 ≤ s) (a b c d : Pod A) :
    (pair a b).Ds s (pair c d) = a.Ds s c + b.Ds s d := by
  simp only [pair, StateSpace.cfamily, StateSpace.cpile, StateSpace.creindex, StateSpace.Ds_reindex hs, StateSpace.Ds_pile hs]
  rw [Fintype.sum_bool, add_comm]
  rfl

lemma heated_Ds {k : ℝ} (hk : 1 ≤ k) (hx : Arc x.1 x.2) (hy : Arc y.1 y.2)
    {s : ℝ} (hs : 0 ≤ s) :
    (heated k x).1.Ds s (heated k y).1 + (heated k x).2.Ds s (heated k y).2 ≤
      x.1.Ds s y.1 + x.2.Ds s y.2 := by
  rw [← pair_Ds hs, ← pair_Ds hs]
  refine heated_rel hk hx hy (fun a b => a.Ds s b ≤ _)
    ((StateSpace.lowerSemicontinuous_Ds s).isClosed_preimage _) ?_ ?_
  · intro a b h
    refine (StateSpace.Ds_wCenter hs a b).trans ((lintegral_mono h).trans ?_)
    simp
  · intro z
    simp only [pairDisk, ← Mission.facts.label, StateSpace.Ds_act hs (Mission.rotation.label_det _),
      le_refl]

end

/-! ## The vertical budget -/

class Season : Prop where
  stoker : Stoker
  keel : Keel
  harbor : Harbor
  relaxation : Relaxation.{1}

theorem columnEnergies_holds : Stoker → Keel → Harbor → Relaxation.{1} → Season :=
  fun a b c d => ⟨a,b,c,d⟩

namespace Season

attribute [scoped instance] stoker keel harbor relaxation

end Season

open scoped Season

lemma coast [Season] (R : LevelThreeModel) : Coast R.g R.p := Harbor.coast R.fleet R.fits

lemma area_pos [Season] (R : LevelThreeModel) : 0 < R.g.area.real Set.univ := by
  have := Harbor.finite (coast R)
  exact measureReal_univ_pos

variable [Digit] [Season] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
variable {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lipschitz and energy budget on balanced disk fields. -/
structure Budget (R : LevelThreeModel) (L : ℝ≥0) (M : ℝ) (f : ℍ → ComplexState A t ι) : Prop where
  bal : StateSpace.Balanced f
  lip : LipschitzWith L f
  cost : StateSpace.price R.p f ≤ M

variable {R : LevelThreeModel} {L : ℝ≥0} {M : ℝ}
variable {f g : ℍ → ComplexState A t ι}

omit [DecidableEq ι] in
private lemma lower {g : ℕ → ℍ → ComplexState A t ι} (hg : ∀ n, StateSpace.AdmissibleBalancedField R (g n))
    (hf : StateSpace.AdmissibleBalancedField R f) (bound : ∀ n, StateSpace.price R.p (g n) ≤ M) (z : ℍ)
    (close : Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    StateSpace.price R.p f ≤ M := by
  have d : Tendsto (fun n => d₂ R.g R.p (g n) f) atTop (𝓝 0) := by
    have key : Tendsto (fun n => √(dist (g n z) (f z) ^ 2 * R.g.area.real Set.univ))
        atTop (𝓝 0) := by
      simpa using (((close.dist (tendsto_const_nhds (x := f z))).pow 2).mul_const
        (R.g.area.real Set.univ)).sqrt
    refine key.congr' (.of_forall fun n => ?_)
    rw [← d₂_sq_const _ R.fleet.surj (fun x => (hg n).balanced.fixed hf.balanced x z)]
    exact Real.sqrt_sq (d₂_nonneg R.g R.p (g n) f)
  have H := Relaxation.facts hf.ready
  have low := H.lower g f (fun n => (H.test (hg n).admissible).toSquare)
    (H.test hf.admissible).toSquare d
  have m : 0 ≤ M := ((hg 0).house.nonneg (coast R)).trans (bound 0)
  refine ((congrArg ENNReal.toReal (H.eq hf.admissible)).symm).trans_le ?_
  refine ENNReal.toReal_le_of_le_ofReal m (low.trans ?_)
  refine liminf_le_of_frequently_le ?_
  refine Frequently.of_forall fun n => ?_
  rw [← ENNReal.ofReal_toReal (H.test (hg n).admissible).finite.ne, H.eq (hg n).admissible]
  exact ENNReal.ofReal_le_ofReal (bound n)

omit [DecidableEq ι] in
lemma Budget.heat (h : Budget R L M f) : StateSpace.AdmissibleBalancedField R f :=
  h.bal.heated h.lip.locallyLipschitz R

lemma Budget.limit {g : ℕ → ℍ → ComplexState A t ι} (h : ∀ n, Budget R L M (g n))
    (lim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    Budget R L M f := by
  have bal : StateSpace.Balanced f := by
    intro a z
    have ct := StateSpace.isometry_act (A := A) (t := t) (g := scene ι a) (by simp)
    exact tendsto_nhds_unique_of_eventuallyEq (lim _) ((ct.continuous.tendsto _).comp (lim z))
      (.of_forall fun n => (h n).bal a z)
  have lip : LipschitzWith L f :=
    LipschitzWith.of_dist_le_mul fun x y =>
      le_of_tendsto' ((lim x).dist (lim y)) fun n => (h n).lip.dist_le_mul x y
  exact ⟨bal, lip, lower (fun n => (h n).heat) (bal.heated lip.locallyLipschitz R)
    (fun n => (h n).cost) _ (lim UpperHalfPlane.I)⟩

lemma Budget.act (h : Budget R L M f)
    {P : Matrix (ι × Bool) _ ℝ} (d : P.det ≠ 0)
    (comm : ∀ a : SL(2,ℝ), P * scene ι a = scene ι a * P) :
    Budget R L M (fun z => (f z).act P) where
  bal a z := by
    have nz : (scene ι a).det ≠ 0 := by simp
    dsimp only
    rw [h.bal a z, ← StateSpace.act_mul d nz, comm, StateSpace.act_mul nz d]
  lip := by simpa only [one_mul, Function.comp_def] using (StateSpace.isometry_act d).lipschitzWith.comp h.lip
  cost := (StateSpace.House.frame (coast R) h.heat.house.span P d).trans_le h.cost

lemma Budget.center {u : ℍ → C(Circle, ComplexState A t ι)}
    (h : ∀ θ, Budget R L M (fun z => u z θ)) :
    Budget R L M (fun z => wCenter (u z)) where
  bal a z :=
    ((StateSpace.wMap_act (g := scene ι a) (by simp)).map _ _
      (fun θ => ((h θ).bal a z).symm)).symm
  lip := LipschitzWith.of_dist_le_mul fun x y =>
    center_dist (fun θ => (h θ).lip.dist_le_mul x y)
  cost := by
    have span : ∃ d, ∀ θ, Depth.Span d R.g R.p (fun z => u z θ) := by
      -- adapted from PeriodBounds.HodgeBounds.CalibrationTransfer, coverDepthLaw_holds
      refine ⟨⟨R.p UpperHalfPlane.I, L + 1, by positivity, 0, le_rfl⟩, fun θ x K hk => ?_⟩
      simp [Depth.bound] at hk
      filter_upwards [(Keel.mile R.fleet.toModel R.fits).local_eq x] with z hz
      rw [hz]
      exact ((h θ).lip.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    obtain ⟨-, hi, le⟩ := StateSpace.House.center (coast R) (fun θ => (h θ).heat.house) span
    refine le.trans ((integral_mono hi (integrable_const M) (fun θ => (h θ).cost)).trans ?_)
    simp

/-! ## Budget invariant for heating -/

open Vec
local notation "J" => ComplexState A Therm.unit Bool

lemma heat_budget {k : ℝ} (hk : 1 ≤ k) {x y : Row A}
    (hx : Arc x.1 x.2) (hy : Arc y.1 y.2)
    (V : J → J → ℍ → ComplexState A t ι)
    (hw : ∀ z, WMap₂ (fun a b => V a b z))
    (initial : ∀ z, Budget R L M (V (pairDisk x.1 x.2 z) (pairDisk y.1 y.2 z))) :
    Budget R L M (V (pair (heated k x).1 (heated k x).2)
      (pair (heated k y).1 (heated k y).2)) := by
  refine heated_rel hk hx hy (fun a b => Budget R L M (V a b)) ?_ ?_ initial
  · apply IsSeqClosed.isClosed
    intro f x hf lim
    exact Budget.limit hf (fun z => ((hw z).continuous.tendsto _).comp lim)
  · intro a b h
    let u (z) : C(Circle, ComplexState A t ι) :=
      ⟨_, (hw z).continuous.comp (a.continuous.prodMk b.continuous)⟩
    have eq : V (wCenter a) (wCenter b) = fun z => wCenter (u z) :=
      funext fun z => (hw z).map _ _ _ (fun _ => rfl)
    rw [eq]
    exact Budget.center h

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.StepProfileLaws

/-! ## The 2×2 square

Heating along rows; applying the vertical budget to a field built from columns.
-/

open SurfaceMetric SurfaceEnergy Heat OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped UpperHalfPlane NNReal MatrixGroups
open scoped Kinetic Stoker Season
open Matrix Vec

/-- Boolean square of complex wires; sum lists columns side by side. -/
abbrev Quad := Bool ⊕ Bool

/-- Transpose the square. -/
def turn : Equiv.Perm Quad := Equiv.swap (.inl true) (.inr false)

/-! ### Row and column actions -/

local notation "J" => Bool × Bool
local notation "Q" => Quad × Bool
local notation "Small" => Matrix J J ℝ
local notation "Big" => Matrix Q Q ℝ
local notation "Sl" => SL(2,ℝ)

abbrev sortOut : Q ≃ (J ⊕ J) := Equiv.sumProdDistrib ..

/-- Act on each column. -/
def col (A : Small) : Big := Matrix.reindex sortOut.symm sortOut.symm (fromBlocks A 0 0 A)

lemma col_scene (g : Sl) : col (scene Bool g) = scene Quad g := by
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;>
    simp [scene_apply, col, sortOut]

lemma col_mul (A B : Small) : col (A * B) = col A * col B := by
  simp only [col, Matrix.reindex_apply, Equiv.symm_symm]
  rw [← submatrix_mul _ _ _ _ _ sortOut.bijective, fromBlocks_multiply]
  simp

lemma dcol {A : Small} (d : A.det ≠ 0) : (col A).det ≠ 0 := by
  rw [col, det_reindex_self, det_fromBlocks_zero₂₁]
  exact mul_ne_zero d d

abbrev turnR : Q ≃ Q := turn.prodCongr (Equiv.refl _)

/-- Act on each row. -/
def row (A : Small) : Big := Matrix.reindex turnR turnR (col A)

lemma drow {A : Small} (d : A.det ≠ 0) : (row A).det ≠ 0 := by
  rw [row, det_reindex_self]
  exact dcol d

lemma col_realify (A : Two) :
    col (realify A) = realify (fromBlocks A 0 0 A) := by
  rw [realify_fromBlocks, realify_zero]
  rfl

lemma row_realify (A : Two) :
    row (realify A) = realify
      (fromBlocks (A false false • 1) (A false true • 1) (A true false • 1) (A true true • 1)) := by
  rw [row, col_realify, turnR, ← realify_reindex]
  apply congrArg realify
  ext (i|i) (j|j) : 1 <;>
    cases i <;> cases j <;> simp [turn, Equiv.swap_apply_def]

variable [Season]

lemma commute (h g : Sl) :
    row (labelRot h) * col (labelRot g) = col (labelRot g) * row (labelRot h) := by
  rw [Mission.rotation.label_eq, Mission.rotation.label_eq g, row_realify, col_realify,
    ← realify_mul, ← realify_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- Row action in the elliptic column basis. -/
def roll (h : Sl) : Big := col toF * row (labelRot h) * (col toF)⁻¹

lemma dRoll (h : Sl) : (roll h).det ≠ 0 := by
  have d := dcol Mission.rotation.toF_det
  rw [roll, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (mul_ne_zero d (drow (Mission.rotation.label_det h))) (inv_ne_zero d)

lemma axis (h : Sl) : roll h * col toF = col toF * row (labelRot h) := by
  rw [roll, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (dcol Mission.rotation.toF_det)),
    mul_one]

lemma col_basis (g : Sl) :
    scene Quad g * col toF = col toF * col (labelRot g) := by
  rw [← col_scene, ← col_mul, ← Mission.rotation.intertwine, col_mul]

lemma roll_scene (h g : Sl) :
    roll h * scene Quad g = scene Quad g * roll h := by
  have u : IsUnit (col toF) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (dcol Mission.rotation.toF_det))
  apply u.mul_left_inj.mp
  rw [mul_assoc, mul_assoc, axis, col_basis, ← mul_assoc, axis,
    mul_assoc, commute, ← mul_assoc, ← col_basis, mul_assoc]

def lens (z : ℍ) : Small := toF * labelRot z.toSL2R

lemma dLens (z : ℍ) : (lens z).det ≠ 0 := by
  rw [lens, det_mul]
  exact mul_ne_zero Mission.rotation.toF_det (Mission.rotation.label_det _)

lemma roll_lens (h : Sl) (z : ℍ) :
    roll h * col (lens z) = col (lens z) * row (labelRot h) := by
  rw [lens, col_mul, ← mul_assoc, axis, mul_assoc, commute, mul_assoc]

/-! ### From rows to a vertical field -/

variable [Digit] {A : Arena}
local notation "Y" => ComplexState A Therm.unit Bool
local notation "W" => ComplexState A Therm.unit Quad
local notation "N" => Pod A

def weave (x y : Y) : W := (x.ctensor y).creindex turn

def field (x y : Y) (z : ℍ) : W := (weave x y).act (col (lens z))

variable [A.FlagInterpolation] [A.Fold]

lemma field_W (z : ℍ) : WMap₂ (fun x y : Y => field x y z) := by
  -- As in StateSpace.wMap_ctensor.
  let F (w : W) := (w.creindex turn).act (col (lens z))
  have h : WMap F :=
    (StateSpace.wMap_act (dcol (dLens z))).comp (StateSpace.wMap_creindex turn)
  refine ⟨h.continuous.comp StateSpace.wMap_ctensor.continuous, fun a b v eq => ?_⟩
  let u : C(Circle,W) :=
    ⟨_, StateSpace.wMap_ctensor.continuous.comp (a.continuous.prodMk b.continuous)⟩
  change F _ = _
  rw [StateSpace.wMap_ctensor.map a b u fun _ => rfl]
  exact h.map u v eq

lemma act_col {P : Small} (d : P.det ≠ 0) (x y : Y) :
    (x.ctensor y).act (col P) = (x.act P).ctensor (y.act P) := by
  rw [col, StateSpace.ctensor, StateSpace.ctensor, StateSpace.act_reindex, StateSpace.act_tensor d d]
  rw [det_fromBlocks_zero₂₁]
  exact mul_ne_zero d d

lemma act_row {P : Small} (d : P.det ≠ 0) (x y : Y) :
    (weave x y).act (row P) = weave (x.act P) (y.act P) := by
  rw [row, weave, StateSpace.creindex, StateSpace.act_reindex (dcol d), act_col d]
  rfl

lemma weave_pair (a b c d : N) :
    weave (pair a b) (pair c d) = (pair a c).ctensor (pair b d) := by
  simp only [weave, pair, StateSpace.ctensor_cfamily, StateSpace.creindex_cfamily]
  apply congrArg StateSpace.cfamily
  funext i
  rcases i with (_|_) | (_|_) <;> rfl

lemma field_row (x y : Y) (h : Sl) (z : ℍ) :
    field (x.act (labelRot h)) (y.act (labelRot h)) z = (field x y z).act (roll h) := by
  have nz := Mission.rotation.label_det h
  have dz := dcol (dLens z)
  rw [field, field, ← act_row nz, ← StateSpace.act_mul dz (drow nz),
    ← StateSpace.act_mul (dRoll h) dz, roll_lens]

variable [A.Spry]

lemma lens_pair (a b : N) (z : ℍ) :
    (pair a b).act (lens z) = disk a b z := by
  rw [lens, StateSpace.act_mul Mission.rotation.toF_det (Mission.rotation.label_det _),
    Mission.facts.label]
  rfl

/-- StepProfileLaws from pure rows. -/
def pattern (x y : Row A) := field (pair x.1 x.2) (pair y.1 y.2)

lemma pattern_apply (x y : Row A) (z : ℍ) :
    pattern x y z = (disk x.1 y.1 z).ctensor (disk x.2 y.2 z) := by
  rw [pattern, field, weave_pair, act_col (dLens z), lens_pair, lens_pair]

lemma pattern_dist (x y : Row A) (z w : ℍ) :
    dist (pattern x y z) (pattern x y w) ^ 2 =
      dist (disk x.1 y.1 z) (disk x.1 y.1 w) ^ 2 +
      dist (disk x.2 y.2 z) (disk x.2 y.2 w) ^ 2 := by
  rw [pattern_apply, pattern_apply, StateSpace.sq_ctensor]

variable {x y : Row A}

lemma pattern_lip : (∃ L, LipschitzWith L (pattern x y)) ↔
    (∃ L, LipschitzWith L (disk x.1 y.1)) ∧ (∃ L, LipschitzWith L (disk x.2 y.2)) := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨⟨L,LipschitzWith.of_dist_le_mul fun z w => le_trans ?_ (h.dist_le_mul z w)⟩,
      ⟨L,LipschitzWith.of_dist_le_mul fun z w => le_trans ?_ (h.dist_le_mul z w)⟩⟩ <;>
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, pattern_dist]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · rintro ⟨⟨L,h⟩,⟨L',h'⟩⟩
    refine ⟨L+L', LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [NNReal.coe_add, add_mul]
    refine le_trans ?_ (add_le_add (h.dist_le_mul z w) (h'.dist_le_mul z w))
    apply le_of_sq_le_sq _ (by positivity)
    rw [pattern_dist, add_sq]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

lemma pattern_bal (h : Arc x.1 y.1) (h' : Arc x.2 y.2) : StateSpace.Balanced (pattern x y) := by
  intro g z
  rw [pattern_apply, pattern_apply, Mission.facts.disk_smul h.1 h.2.1,
    Mission.facts.disk_smul h'.1 h'.2.1, ← col_scene, act_col (by simp)]

variable {P : PairGauge}

lemma fee (R : LevelThreeModel) (p : Matches P) {a b : N} (h : Arc a b) :
    StateSpace.price R.p (disk a b) = R.g.area.real Set.univ * P.H a b / 4 := by
  refine ((Mission.fees R.fleet R.fits p).disk_fee h (R.mon Bool) (R.mon_rep _) ?_).2
  intro d
  obtain ⟨γ,rfl⟩ := R.gamma.surjective d
  refine ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) γ.val, fun z => R.gamma_apply γ z, ?_⟩
  rw [LevelThreeModel.mon, MulEquiv.symm_apply_apply]
  exact map_scene Bool (Int.castRingHom ℝ) _

lemma pattern_price (R : LevelThreeModel) (p : Matches P) (h : Arc x.1 y.1) (h' : Arc x.2 y.2) :
    StateSpace.price R.p (pattern x y) = R.g.area.real Set.univ * (P.H x.1 y.1 + P.H x.2 y.2) / 4 := by
  obtain ⟨tensor, ht⟩ := (disk_heat h R).house.tensor (coast R) (disk_heat h' R).house
  have hr := (tensor.reindex (coast R) sortOut.symm).2
  rw [show pattern x y = _ from funext (pattern_apply x y)]
  rw [mul_add, add_div, ← fee R p h, ← fee R p h']
  exact hr.trans ht

private lemma pattern_budget {R : LevelThreeModel} {L : ℝ≥0} {M : ℝ} {k : ℝ}
    (hk : 1 ≤ k) (hx : Arc x.1 x.2) (hy : Arc y.1 y.2) (h : Budget R L M (pattern x y)) :
    Budget R L M (pattern (heated k x) (heated k y)) := by
  apply heat_budget hk hx hy field field_W
  intro z
  have eq : field (pairDisk x.1 x.2 z) (pairDisk y.1 y.2 z) =
      fun w => (pattern x y w).act (roll z.toSL2R) := by
    funext w
    simp only [pairDisk, ← Mission.facts.label, field_row, pattern]
  rw [eq]
  exact h.act (dRoll _) (roll_scene _)

private lemma arc {a b : N} (ha : a.Maxwell) (hb : b.Maxwell)
    (h : ∃ L, LipschitzWith L (disk a b)) : Arc a b :=
  ⟨ha,hb,(Mission.facts.diskLip ha hb).2 (h.choose_spec.locallyLipschitz)⟩

/-- Row comparison before clamping (for two rows with Arc rows and columns). -/
theorem compare (p : Matches P) {k : ℝ}
    (hk : 1 ≤ k) (hx : Arc x.1 x.2) (hy : Arc y.1 y.2)
    (h : Arc x.1 y.1) (h' : Arc x.2 y.2) :
    RowComparison P k 0 x y (heated k x) (heated k y) := by
  obtain ⟨R⟩ := Triad.reef
  obtain ⟨L,lip⟩ := pattern_lip.mpr ⟨disk_lip h,disk_lip h'⟩
  have bd := pattern_budget (R := R) (L := L) hk hx hy ⟨pattern_bal h h',lip,le_rfl⟩
  have ax := (identifies hk hx).1
  have ay := (identifies hk hy).1
  obtain ⟨left,right⟩ := pattern_lip.mp ⟨_,bd.lip⟩
  have al := arc ax.1 ay.1 left
  have ar := arc ax.2.1 ay.2.1 right
  refine ⟨heated_dist hk hx hy, fun hs => ?_, al, ar, ?_⟩
  · simpa using heated_Ds hk hx hy hs
  have c := bd.cost
  rw [pattern_price _ p al ar, pattern_price _ p h h',
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4),
    mul_le_mul_iff_right₀ (area_pos R)] at c
  simpa using c

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.StepProfileLaws

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

/-! ## Heating theorem -/

open Vec
open scoped Kinetic Stoker Season

section

variable [Season] [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
variable {k C : ℝ} {x y : Row A} {P : PairGauge}

lemma SetRow.arc (hx : SetRow k C x) (hk : 1 ≤ k) : Arc x.1 x.2 := hx.1.arc hx.2 hk

lemma SetRow.step_ok (hx : SetRow k C x) (hk : 1 ≤ k) : SetRow k C (step k C x) :=
  let h := (identifies hk (hx.arc hk)).1
  ⟨⟨_,h.1,rfl⟩,⟨_,h.2.1,rfl⟩⟩

theorem warmth (p : Matches P) (hk : 1 ≤ k) (C : ℝ) : Warmth A P k C where
  identifies hx := identifies hk (hx.arc hk)
  base hx := base hk (hx.arc hk)
  preserves hx := hx.step_ok hk
  compares {x y} hx hy := by
    have pre := StepProfileLaws.compare p hk (hx.arc hk) (hy.arc hk) (hx.1.arc hy.1 hk) (hx.2.arc hy.2 hk)
    have u := hx.step_ok hk
    have v := hy.step_ok hk
    refine ⟨pre, ?_, ?_, u.1.arc v.1 hk, u.2.arc v.2 hk, ?_⟩
    · refine le_trans (add_le_add ?_ ?_) pre.distance <;>
        exact pow_le_pow_left₀ dist_nonneg (dist_clamp ..) 2
    · intro s hs
      unfold step
      refine (add_le_add (defect_clamp hk hs ..) (defect_clamp hk hs ..)).trans ?_
      rw [add_add_add_comm]
      exact add_le_add (by simpa using pre.defect hs) (by norm_num [error])
    · refine (add_le_add (H_clamp p hk pre.orbit1) (H_clamp p hk pre.orbit2)).trans ?_
      rw [add_add_add_comm]
      exact add_le_add (by simpa using pre.cost) (by rw [div_mul_eq_div_div_swap, add_halves])

end

theorem heatingBound_holds [Season] : HeatingClaim where
  meter := Meter.canonical
  warmth := by
    intro _ _ hP _ _ _ _ _ hk C
    exact warmth hP hk C

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
