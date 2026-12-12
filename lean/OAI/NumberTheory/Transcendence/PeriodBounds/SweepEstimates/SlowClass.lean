module

import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.InitialBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergies
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RealMatrixAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.EllipticPair
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalActivation

/-!
# §G5 (*Arithmetic estimates*): the elliptic pair and slow class

We bring in the Theta estimate at the seed; transfer both to row bounds
and to arbitrary slow inputs by the C10 EVI. Also see `cayley_square` for
the basis-change computation used here and `Pilot.begins` for the result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open Vec LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped MatrixGroups UpperHalfPlane

/-- Assumptions (discharged in assembly). -/
class Aura : Prop where
  compass : Compass
  season : Season

theorem slowClass_holds : Compass → Season → Aura := Aura.mk

namespace Aura
attribute [scoped instance] compass season
end Aura

open scoped Kinetic Compass Season Stoker Aura

/-! ## The Cayley transform of the elliptic pair -/

section

open scoped ComplexConjugate
open Matrix

private def star₁ : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  diagonal (fun i => if i = (false,true) then -1 else 1)

private lemma matrix : toF * star₁ = realify (cayley.map conj) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [star₁, mul_diagonal, toF, of_apply]
  cases i <;> cases u <;> cases j <;> cases v <;>
    simp [realify, cayley, twoByTwo]

variable [Digit] [Aura] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

/-- The tensor square in elliptic (§F) basis and the pair in disk basis. -/
lemma cayley_square {x : ComplexState A t Unit} (h : x.Maxwell) :
    (pair x.conj x).act toF = StateSpace.cfamily fun _ => x := by
  have q : pair x.conj x = (StateSpace.cfamily fun _ => x).act star₁ := by
    rw [pair, act_cfamily _ (pick (conjMatrix Unit) 1)]
    · congr 1; funext i
      cases i
      · rfl
      · exact (StateSpace.act_one x).symm
    · rintro (_|_)
      · exact conjMatrix_det_ne Unit
      simp [pick]
    · rintro (_|_) (_|_) p q <;> simp [star₁, diagonal_apply, pick,
        conjMatrix_def, one_apply]
  have d : star₁.det ≠ 0 := by
    rw [star₁, det_diagonal, Finset.prod_ne_zero_iff]
    intros; split <;> simp
  rw [q, ← StateSpace.act_mul Mission.rotation.toF_det d, matrix]
  apply cfamily_const_label h
  rw [star_eq_conjTranspose, ← conjTranspose_map conj (fun _ => rfl),
    ← Matrix.map_mul, ← star_eq_conjTranspose, Mission.rotation.cayley_unitary]
  simp

end

/-! ## Row EVI estimate -/

section

open SurfaceEnergy Heat

variable [Digit] [Aura] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]

lemma evi {P : PairGauge} (p : Matches P) {k : ℝ} (hk : 1 ≤ k)
    {x y : Row A} (hx : Arc x.1 x.2) (hy : Arc y.1 y.2) :
    CuspComparison.shallow k * P.H (heated k x).1 (heated k x).2 ≤
      2 * (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) + CuspComparison.shallow k * P.H y.1 y.2 := by
  obtain ⟨R⟩ := SurfaceMetric.Triad.reef
  obtain ⟨arc, sim, -⟩ := identifies hk hx
  have nx := disk_heat hx R
  have ny := disk_heat hy R
  have h : 2 * CuspComparison.shallow k * StateSpace.price R.p (disk (heated k x).1 (heated k x).2) ≤
      d₂ R.g R.p (disk x.1 x.2) (disk y.1 y.2) ^ 2 +
        2 * CuspComparison.shallow k * StateSpace.price R.p (disk y.1 y.2) := by
    rw [← sim]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((Stove.ready nx.ready nx.admissible).evi ny.admissible (warm_time hk))
  rw [StepProfileLaws.fee R p arc, StepProfileLaws.fee R p hy, d₂_sq_const (T := ℍ) R.g R.fleet.surj
    (Mission.facts.disk_dist x.1 x.2 y.1 y.2), Laws.domains.dist_pair] at h
  apply le_of_mul_le_mul_left _ (area_pos R)
  linear_combination 2 * h

end

namespace Oven

variable [Digit] {α : Type} {B : Batch α} {o : Oven B} {x y z : Stick B}

/-! ## Distances on two scales -/

lemma tends (o : Oven B) : Tendsto o.r B.U atTop :=
  Real.tendsto_log_atTop.comp o.K.grows

lemma rpos (o : Oven B) : ∀ᶠ i in B.U, 0 < o.r i := o.tends.eventually (eventually_gt_atTop 0)

lemma shrink (o : Oven B) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => (o.r i ^ p)⁻¹) B.U (𝓝 0) :=
  ((tendsto_rpow_atTop hp).comp o.tends).inv_tendsto_atTop

lemma Together.symm (h : o.Together x y) : o.Together y x := by
  simpa only [Together, dist_comm] using h

/-- In distance units (as in the text). -/
lemma together_iff :
    o.Together x y ↔ Tendsto (fun i => dist (x i) (y i) / √(o.r i)) B.U (𝓝 0) := by
  unfold Together
  constructor
  · intro h
    simpa [Real.sqrt_div, Real.sqrt_sq] using h.sqrt
  · intro h
    have g := h.pow 2
    rw [zero_pow two_ne_zero] at g
    apply g.congr'
    filter_upwards [o.rpos] with i hi
    rw [div_pow, Real.sq_sqrt hi.le]

private lemma via {s : α → ℝ} (hs : ∀ᶠ i in B.U, 0 ≤ s i)
    (h : Tendsto (fun i => dist (x i) (y i) / s i) B.U (𝓝 0))
    (g : Tendsto (fun i => dist (y i) (z i) / s i) B.U (𝓝 0)) :
    Tendsto (fun i => dist (x i) (z i) / s i) B.U (𝓝 0) := by
  have e := h.add g
  rw [add_zero] at e
  refine squeeze_zero' (hs.mono fun i hi => div_nonneg dist_nonneg hi)
    (hs.mono fun i hi => by simp only [← add_div]; gcongr; exact dist_triangle ..) e

lemma Together.trans (h : o.Together x y) (g : o.Together y z) : o.Together x z := by
  rw [together_iff] at h g ⊢
  exact via (.of_forall fun i => Real.sqrt_nonneg _) h g

/-- Distance negligible at the class-defining r^(3/4) scale. -/
def Close (o : Oven B) (x y : Stick B) : Prop :=
  Tendsto (fun i => dist (x i) (y i) / o.r i ^ (3 / 4 : ℝ)) B.U (𝓝 0)

lemma Close.symm (h : o.Close x y) : o.Close y x := by
  simpa only [Close, dist_comm] using h

lemma Close.trans (h : o.Close x y) (g : o.Close y z) : o.Close x z :=
  via (o.rpos.mono fun _ hi => Real.rpow_nonneg hi.le _) h g

lemma close_of_sq {c : ℝ}
    (h : Tendsto (fun i => dist (x i) (y i) ^ 2 / o.r i) B.U (𝓝 c)) :
    o.Close x y := by
  have g := h.sqrt.mul (o.shrink (p := 1/4) (by norm_num))
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards [o.rpos] with i hi
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg, Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, div_div, ← Real.rpow_add hi]
  ring_nf

lemma Together.close (h : o.Together x y) : o.Close x y := close_of_sq h

variable {X Y Z : StickPair B}

lemma PairsTogether.trans (h : o.PairsTogether X Y) (g : o.PairsTogether Y Z) :
    o.PairsTogether X Z := ⟨h.1.trans g.1, h.2.trans g.2⟩

omit [Digit] in
lemma split_lim {l : Filter α} {f g : α → ℝ}
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i) :
    Tendsto (fun i => f i + g i) l (𝓝 0) ↔ Tendsto f l (𝓝 0) ∧ Tendsto g l (𝓝 0) := by
  constructor
  · exact fun h => ⟨squeeze_zero' hf (hg.mono fun _ hi => le_add_of_nonneg_right hi) h,
      squeeze_zero' hg (hf.mono fun _ hi => le_add_of_nonneg_left hi) h⟩
  · rintro ⟨h, g⟩; simpa using h.add g

lemma pairs_iff :
    o.PairsTogether X Y ↔ Tendsto (fun i =>
      (dist (X.1 i) (Y.1 i) ^ 2 + dist (X.2 i) (Y.2 i) ^ 2) / o.r i) B.U (𝓝 0) := by
  unfold PairsTogether Together
  simp only [add_div]
  rw [split_lim]
  all_goals filter_upwards [o.rpos]; intros; positivity

lemma pairs_disk [Aura] [B.VanishingBatch] [∀ i, (B.arena i).Spry] (z : α → ℍ) :
    o.PairsTogether X Y ↔ Tendsto (fun i => dist
      (disk (X.1 i) (X.2 i) (z i)) (disk (Y.1 i) (Y.2 i) (z i)) ^ 2 / o.r i) B.U (𝓝 0) := by
  simp only [pairs_iff, Mission.facts.disk_dist, Laws.domains.dist_pair]

variable [B.VanishingBatch]

lemma Slow.close (h : o.Slow x) : o.Close x (wick B) := h.little

lemma Slow.near (h : o.Slow x) (g : o.Slow y) : o.Close x y :=
  h.close.trans g.close.symm

/-! ## Context -/

end Oven

variable [Digit] [Aura] {α : Type} {B : Batch α} [B.VanishingBatch]

/-- Set-up for §§G5–6. -/
structure Pilot (o : Oven B) (P : PairGauge) (a : Activation B) where
  matchesP : Matches P
  d : Therm → Bond
  inc : a.TracedActivation o.K d
  reef : SurfaceMetric.LevelThreeModel
  theta : a.Theta o.K reef.p
  starts : o.Starts a

namespace Pilot

variable {o : Oven B} {P : PairGauge} {a : Activation B} (p : Pilot o P a)
include p
variable {x y z : Stick B} {X Y Z : StickPair B}

lemma wt : B.Trace o.K := p.inc.trace
lemma large (i : α) : 1 < o.k i := (by norm_num : (1 : ℝ) < 2).trans_le (p.wt.large i)
lemma high (i : α) : 1 ≤ o.k i := (p.large i).le
lemma rp (i : α) : 0 < o.r i := Real.log_pos (p.large i)
lemma dim : a.Diamond o.K .unit (p.d .unit) :=
  p.inc.diamond _ (by simp [Therm.width_unit])
lemma minus : (a.minus Therm.unit).Good :=
  (corral_minus p.dim).good
lemma plus : (a.plus Therm.unit).Good :=
  (corral_plus p.dim).good

lemma scale {f : α → ℝ} {c : ℝ} :
    B.eval f = algebraMap ℝ _ c ↔ Tendsto (fun i => f i / o.r i) B.U (𝓝 c) := by
  rw [B.eval_tendsto_iff]
  simp only [p.wt.weight, div_eq_mul_inv, Oven.r, Oven.k, mul_comm]

lemma sq_scale (hx : x.Good) (hy : y.Good) {c : ℝ} :
    x.obj.sq y.obj = algebraMap ℝ _ c ↔
      Tendsto (fun i => dist (x i) (y i) ^ 2 / o.r i) B.U (𝓝 c) := by
  rw [← p.scale, ← hx.shows.sq hy.shows]
  rfl

lemma together (hx : x.Good) (hy : y.Good) :
    o.Together x y ↔ x.obj.sq y.obj = 0 := by
  rw [Oven.Together, ← p.sq_scale hx hy, map_zero]

omit p in
lemma wick_obj : (wick B).obj = B.MC .unit := (B.shows_mc .unit).eq

lemma together_of_eq (hx : x.Good) (hy : y.Good) (h : x.obj = y.obj) : o.Together x y := by
  rw [p.together hx hy, h, FullBand.sq_self]

/-! ## Initial clamping -/

lemma seed1_eq : (o.seed a).1.obj = (a.minus _).obj :=
  o.repeatable.fixed p.minus p.starts.2.1

lemma seed2_eq : (o.seed a).2.obj = (a.plus _).obj :=
  o.repeatable.fixed p.plus p.starts.2.2

lemma wick_eq : (o.pinch (wick B)).obj = (wick B).obj :=
  o.repeatable.fixed Oven.wick_good p.starts.1

lemma initial : o.PairsTogether (o.seed a) (a.minus _, a.plus _) :=
  ⟨p.together_of_eq (o.pinch_good p.minus) p.minus p.seed1_eq,
    p.together_of_eq (o.pinch_good p.plus) p.plus p.seed2_eq⟩

lemma slow₁ : o.Slow (o.seed a).1 := by
  refine ⟨fun i => ⟨_, p.dim.minus i, rfl⟩, ?_⟩
  suffices o.Close (wick B) (a.minus _) from p.initial.1.close.trans this.symm
  refine Oven.close_of_sq (c := Therm.unit.width ^ 2) ((p.sq_scale Oven.wick_good p.minus).mp ?_)
  rw [wick_obj]
  exact p.dim.minus_edge.sq

lemma slow₂ : o.Slow (o.seed a).2 := by
  refine ⟨fun i => ⟨_, p.dim.plus i, rfl⟩, ?_⟩
  suffices o.Close (wick B) (a.plus _) from p.initial.2.close.trans this.symm
  refine Oven.close_of_sq (c := Therm.unit.width ^ 2) ((p.sq_scale Oven.wick_good p.plus).mp ?_)
  rw [wick_obj]
  exact p.dim.plus_edge.sq

lemma square (i : α) :
    (pair (a.minus Therm.unit i) (a.plus _ i)).act toF = StateSpace.cfamily (fun _ => a.plus _ i) :=
  cayley_square (p.dim.plus i)

variable [∀ i, (B.arena i).Spry]

lemma square_base (i : α) :
    Oven.pristine a i UpperHalfPlane.I = StateSpace.cfamily (fun _ => a.plus _ i) :=
  (Mission.facts.disk_I ..).trans (p.square i)

lemma square_disk (i : α) (g : SL(2,ℝ)) :
    Oven.pristine a i (g • UpperHalfPlane.I) =
      StateSpace.cfamily (fun _ => (a.plus _ i).act (scene Unit g)) :=
  (Mission.facts.disk_smul (p.dim.minus i) (p.dim.plus i) ..).trans
    ((congrArg (StateSpace.act _) (p.square_base i)).trans (scene_cfamily ..))

lemma near (z : α → ℍ) :
    Tendsto (fun i =>
      dist (o.fieldDisk a i (z i)) (Oven.pristine a i (z i)) ^ 2 / o.r i) B.U (𝓝 0) := by
  have h := (Oven.pairs_disk z).mp p.initial
  exact h

lemma row (hx : o.Slow x) (hy : o.Slow y) (i : α) : Arc (x i) (y i) :=
  (hx.clamped i).arc (hy.clamped i) (p.high i)

lemma arc (i : α) : Arc ((o.seed a).1 i) ((o.seed a).2 i) := p.row p.slow₁ p.slow₂ i

lemma heated_seed (i : α) : StateSpace.AdmissibleBalancedField p.reef (o.fieldDisk a i) :=
  disk_heat (p.arc i) p.reef

/-! ## Comparison with the elliptic activation -/

lemma gentle : CuspComparison.Gentle B.U p.reef.p (o.fieldDisk a) o.k o.tick := by
  apply p.theta Bool _ (fun i => (p.heated_seed i).balanced)
    (fun i => (p.heated_seed i).lip) _ _ (CuspComparison.early_shallow o.K.grows p.large)
  have h := p.near (fun _ => UpperHalfPlane.I)
  simp only [p.square_base] at h
  exact h

abbrev test (o : Oven B) (a : Activation B) := o.clippedMesh (o.seed a)

lemma sim (i : α) :
    StateSpace.simmer (o.fieldDisk a i) (o.tick i) =
      disk ((test o a).1 i) ((test o a).2 i) :=
  (identifies (x := ((o.seed a).1 i, (o.seed a).2 i)) (p.high i) (p.arc i)).2.1

lemma test_arc (i : α) : Arc ((test o a).1 i) ((test o a).2 i) :=
  (identifies (x := ((o.seed a).1 i, (o.seed a).2 i)) (p.high i) (p.arc i)).1

lemma stable_pre : o.PairsTogether (test o a) (o.seed a) := by
  apply (Oven.pairs_disk (fun _ => UpperHalfPlane.I)).mpr
  have h := p.gentle.motion UpperHalfPlane.I
  simp only [p.sim] at h
  exact h

lemma cost_pre :
    Tendsto (fun i => o.tick i / o.r i * P.H ((test o a).1 i) ((test o a).2 i))
      B.U (𝓝 0) := by
  have h := p.gentle.cost.mul_const (4 / p.reef.g.area.real Set.univ)
  rw [zero_mul] at h
  apply h.congr
  intro i
  rw [p.sim, StepProfileLaws.fee p.reef p.matchesP (p.test_arc i)]
  have ha := area_pos p.reef
  change _ / o.r i * _ = _
  field_simp

omit p [∀ i, (B.arena i).Spry] in
lemma pinch_together (h : o.Together x y) : o.Together (o.pinch x) (o.pinch y) := by
  apply squeeze_zero' _ _ h
  · filter_upwards [o.rpos]; intros; positivity
  · filter_upwards [o.rpos] with i hi
    gcongr
    exact dist_clamp ..

lemma stable : o.PairsTogether (o.R (o.seed a)) (o.seed a) := by
  obtain ⟨h,h'⟩ := p.stable_pre.trans p.initial
  exact ⟨pinch_together h, pinch_together h'⟩

end Pilot

omit [Aura] in
abbrev StickPair.row (X : StickPair B) (i : α) : Row (B.arena i) := (X.1 i, X.2 i)

namespace Pilot

variable {o : Oven B} {P : PairGauge} {a : Activation B} (p : Pilot o P a)
include p
variable {x y : Stick B} {X Y : StickPair B}
variable [∀ i, (B.arena i).Spry]

/-! ## Preservation -/

lemma warm (i : α) : Warmth (B.arena i) P (o.k i) o.C :=
  warmth p.matchesP (p.high i) _

lemma step_set (hx : o.Slow x) (hy : o.Slow y) (i : α) :
    SetRow (o.k i) o.C ((o.R (x,y)).row i) :=
  (p.warm i).preserves (x := (x i,y i)) ⟨hx.clamped i, hy.clamped i⟩

lemma step_arc (hx : o.Slow x) (hy : o.Slow y) (i : α) :
    Arc ((o.R (x,y)).1 i) ((o.R (x,y)).2 i) :=
  (p.step_set hx hy i).arc (p.high i)

lemma compares (hx : o.Slow X.1) (hx' : o.Slow X.2)
    (hy : o.Slow Y.1) (hy' : o.Slow Y.2) (i : α) :
    RowComparison P (o.k i) error (X.row i) (Y.row i) ((o.R X).row i) ((o.R Y).row i) :=
  ((p.warm i).compares (x := X.row i) (y := Y.row i)
    ⟨hx.clamped i, hx'.clamped i⟩ ⟨hy.clamped i, hy'.clamped i⟩).2

lemma close_step (hx : o.Slow X.1) (hx' : o.Slow X.2)
    (hy : o.Slow Y.1) (hy' : o.Slow Y.2) :
    o.Close (o.R X).1 (o.R Y).1 ∧ o.Close (o.R X).2 (o.R Y).2 := by
  have h := hx.near hy
  have h' := hx'.near hy'
  unfold Oven.Close at h h' ⊢
  have g := h.add h'
  simp only [add_zero, ← add_div] at g
  have le_aux {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a^2 + b^2 ≤ c^2 + d^2) :
      a ≤ c + d ∧ b ≤ c + d := by
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> nlinarith
  have le (i : α) := le_aux dist_nonneg dist_nonneg (p.compares hx hx' hy hy' i).distance
  constructor
  · apply squeeze_zero' _ _ g
    · filter_upwards [o.rpos]; intros; positivity
    · filter_upwards [o.rpos] with i hi
      gcongr
      exact (le i).1
  · apply squeeze_zero' _ _ g
    · filter_upwards [o.rpos]; intros; positivity
    · filter_upwards [o.rpos] with i hi
      gcongr
      exact (le i).2

lemma preserves (hx : o.Slow x) (hy : o.Slow y) :
    o.Slow (o.R (x,y)).1 ∧ o.Slow (o.R (x,y)).2 := by
  obtain ⟨h,h'⟩ := p.close_step (X := (x,y)) hx hy p.slow₁ p.slow₂
  exact ⟨⟨fun i => (p.step_set hx hy i).1,
    (h.trans p.stable.1.close).trans p.slow₁.close⟩,
    ⟨fun i => (p.step_set hx hy i).2,
    (h'.trans p.stable.2.close).trans p.slow₂.close⟩⟩

omit [∀ i, (B.arena i).Spry] in
lemma error_limit {E : ℝ} :
    Tendsto (fun i => o.k i / o.r i * (E / o.k i)) B.U (𝓝 0) := by
  apply (tendsto_const_nhds.div_atTop (a := E) o.tends).congr
  intro i
  have hk : 0 < o.k i := zero_lt_one.trans (p.large i)
  field_simp

omit [∀ i, (B.arena i).Spry] in
lemma close_scaled (h : o.Close x y) :
    Tendsto (fun i => (o.k i / o.r i) / o.tick i * dist (x i) (y i) ^ 2)
      B.U (𝓝 0) := by
  unfold Oven.Close at h
  have g := (o.shrink (p := 1/10) (by norm_num)).mul (h.pow 2)
  rw [zero_mul] at g
  apply g.congr
  intro i
  have hr := p.rp i
  have hk : 0 < o.k i := zero_lt_one.trans (p.large i)
  have et : o.r i * o.r i ^ (3 / 5 : ℝ) =
      o.r i ^ (1 / 10 : ℝ) * (o.r i ^ (3 / 4 : ℝ)) ^ 2 := by
    nth_rw 1 [← Real.rpow_one (o.r i)]
    rw [← Real.rpow_add hr, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
    norm_num
  have : o.k i / o.r i / o.tick i = 1 / (o.r i * o.r i ^ (3 / 5 : ℝ)) := by
    change _ / (o.k i * o.r i ^ (3 / 5 : ℝ)) = _
    field_simp
  rw [this, et]
  field_simp

lemma test_low : P.LowCost o.K (test o a).1 (test o a).2 := by
  have g := (o.shrink (p := 3/5) (by norm_num)).mul p.cost_pre
  rw [zero_mul] at g
  apply g.congr
  intro i
  have hr := p.rp i
  unfold Oven.tick CuspComparison.shallow
  change (_ : ℝ) * (o.k i * o.r i ^ (3 / 5 : ℝ) / _ * _) = o.k i / o.r i * _
  field_simp

lemma baked_arc (hx : o.Slow x) (hy : o.Slow y) (i : α) :
    Arc ((o.clippedMesh (x,y)).1 i) ((o.clippedMesh (x,y)).2 i) :=
  (identifies (x := (x i, y i)) (p.high i) (p.row hx hy i)).1

lemma baked_low (hx : o.Slow x) (hy : o.Slow y) :
    P.LowCost o.K (o.clippedMesh (x,y)).1 (o.clippedMesh (x,y)).2 := by
  -- EVI with comparison point the heated seed before final clamp.
  have hx' := p.close_scaled ((hx.near p.slow₁).trans p.stable_pre.1.close.symm)
  have hy' := p.close_scaled ((hy.near p.slow₂).trans p.stable_pre.2.close.symm)
  have g := ((hx'.add hy').const_mul 2).add p.test_low
  simp only [add_zero, mul_zero, ← mul_add] at g
  apply squeeze_zero _ _ g
  · intro i
    exact mul_nonneg (div_nonneg (zero_le_one.trans (p.high i)) (p.rp i).le)
      ((Meter.atA p.matchesP).nonneg (p.baked_arc hx hy i))
  · intro i
    have h := evi (x := (x i,y i)) (y := (test o a).row i)
      p.matchesP (p.high i) (p.row hx hy i) (p.test_arc i)
    have hk : 0 < o.k i := zero_lt_one.trans (p.large i)
    have hr := p.rp i
    have ht : 0 < o.tick i := mul_pos hk (Real.rpow_pos_of_pos hr _)
    -- Distribute the positive scaling factor over the bound.
    have m (z : ℝ) :
        o.k i / o.r i * z = (o.k i / o.r i) / o.tick i * (o.tick i * z) := by field_simp
    change o.k i / o.r i * _ ≤ _ + o.k i / o.r i * _
    rw [m, m (P.H ((test o a).1 i) ((test o a).2 i)), mul_left_comm (2:ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)

lemma step_low (hx : o.Slow x) (hy : o.Slow y) :
    P.LowCost o.K (o.R (x,y)).1 (o.R (x,y)).2 := by
  have h := p.baked_low hx hy
  unfold PairGauge.LowCost at h
  have g := h.add (p.error_limit (E := error / 2))
  rw [add_zero] at g
  apply squeeze_zero _ _ g
  · intro i
    exact mul_nonneg (div_nonneg (zero_le_one.trans (p.high i)) (p.rp i).le)
      ((Meter.atA p.matchesP).nonneg (p.step_arc hx hy i))
  · intro i
    change o.k i / o.r i * _ ≤ o.k i / o.r i * _ + _
    rw [← mul_add, div_div]
    gcongr
    · exact div_nonneg (zero_le_one.trans (p.high i)) (p.rp i).le
    exact H_clamp p.matchesP (p.high i) (p.baked_arc hx hy i)

theorem begins : o.Begins P a p.reef where
  square := p.square
  square_disk := p.square_disk
  lip i := disk_lip (p.arc i)
  near z := by simpa only [dist_comm] using p.near z
  gentle := p.gentle
  initial := p.initial
  slow₁ := p.slow₁
  slow₂ := p.slow₂
  stable := p.stable
  realization := p.stable.trans p.initial
  stable_pre := p.stable_pre
  cost_pre := p.cost_pre
  maintains hx hy := ⟨(p.preserves hx hy).1, (p.preserves hx hy).2, p.step_low hx hy⟩

end Pilot

omit [Digit] in
theorem elliptic_holds : EllipticClaim where
  meter := Meter.canonical
  begins := by
    intro _ _ hP _ _ _ _ _ o a ha r hc hb
    exact Pilot.begins (o := o) (a := a) ⟨hP,_,ha,r,hc,hb⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
