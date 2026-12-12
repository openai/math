module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ErrorTolerance
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AssignmentDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Slope
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalRestriction

/-!
# Tiny errors in G10

 Following Estimates G10, §9. Compare also concurrent
work on §G (direct quantitative orbit bound), *p-adic Schanuel* §9.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand Topology
open scoped Matrix.Norms.Frobenius

/-- Interface pending direct rate API. -/
class Direct : Prop where
  estimate [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {I : Type}
    [Fintype I] [DecidableEq I]
    {x : ComplexState A t I} {r : ℝ} (hx : OrbitBound x r)
    {g h : Matrix I I ℂ} (hg : IsUnit g) (hh : IsUnit h)
    (close : ‖g⁻¹ * h - 1‖ ≤ 1/2) :
    dist (x.wire g) (x.wire h) ≤ 2 * r * ‖g⁻¹ * h - 1‖

variable {Ω I : Type} [Fintype I]

/-- Adapted from Charge.frobenius in Exponential.RR.SProgram, same bound
there in log parameters. -/
lemma norm_le_card {g : Matrix I I ℂ} {t : ℝ} (ht : 0 ≤ t) (hg : ∀ i j, ‖g i j‖ ≤ t) :
    ‖g‖ ≤ (Nat.card I : ℝ) * t := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  refine ⟨by positivity, le_trans (b := ∑ _ : I, ∑ _ : I, t^2) ?_ ?_⟩
  · simp only [Real.rpow_two]
    gcongr
    exact hg _ _
  · simp [Nat.card_eq_fintype_card]; exact le_of_eq (by ring)

variable [DecidableEq I]

lemma relative_frame_le {g A : Matrix I I ℂ} (hg : IsUnit g) (ha : IsUnit A)
    (h : Matrix I I ℂ) :
    ‖(g*A)⁻¹ * (h*A) - 1‖ ≤ ‖A⁻¹‖ * ‖g⁻¹‖ * ‖g-h‖ * ‖A‖ := by
  rw [← matL (hg.mul ha), ← Matrix.mul_sub, ← Matrix.sub_mul,
    Matrix.mul_inv_rev, ← Matrix.mul_assoc _ (h - g), norm_sub_rev g]
  apply (norm_mul_le ..).trans
  refine mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)

variable {T D : ℝ} {g : Ω → Matrix I I ℂ}

lemma Firm.clear {u : Ultrafilter Ω} (fg : Firm u T g) (K : LogScale u) :
    Clear K (matrixGerm u g) :=
  Clear.of_bounded (fg.2.mono fun _ h => h.1) T (fg.2.mono fun _ h => h.2)

variable [Digit] [FullBand.Scalars] {B : Batch Ω} [B.VanishingBatch] {t : Therm}

namespace Station
variable {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

variable (p : S.Pitched P σ)
variable (r : S.Ready P σ) (X : S.AdaptedOrientations I)

lemma Ready.result [StateSpace.ComplexFacts] (r : S.Ready P σ) (X : S.AdaptedOrientations I)
    (ug : ∀ᶠ ω in B.U, IsUnit (g ω)) : (X.result g).Shows (X.total.wire g) := by
  have ua := isUnit_flicker.mp X.clear.unit
  rw [AdaptedOrientations.total,tableau, ← wire_mul ug ua]
  apply BandFamily.Shows.wire _ ((ug.and ua).mono fun ω e => e.1.mul e.2)
  exact BandFamily.Shows.cfamily fun i => (r.good ⟨X.range _ i, X.range _ i⟩).shows

variable {h : Ω → Matrix I I ℂ}
variable (lt : max (σ (Nat.card I)) 0 < D)
  (fa : Firm B.U T X.frame) (fg : Firm B.U T g) (fh : Firm B.U T h)
  (close : ∀ᶠ ω in B.U, ∀ i j, ‖g ω i j - h ω i j‖ ≤ Real.exp (-D * S.K.height ω))

variable [Direct]

include r lt fa fg fh close in
lemma Ready.blink :
    ∀ᶠ ω in B.U,
      dist (X.result g ω) (X.result h ω) ≤
      2 * ((Nat.card I : ℝ)^4 * T^3) *
        Real.exp ((σ (Nat.card I) - D) * S.K.height ω) := by
  let a := (Nat.card I : ℝ)^4 * T^3
  have t0 := fa.1
  have small : Tendsto (fun ω => a * Real.exp (-D * S.K.height ω)) B.U (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (S.K.grows.const_mul_atTop_of_neg (neg_neg_of_pos ((le_max_right _ _).trans_lt lt)))).const_mul a
  filter_upwards [r.rate (fun i => (X.deg .plus i,X.deg .minus i)) (fun i =>
      ⟨X.range _ i,X.range _ i⟩), fa.2,fg.2,fh.2,close,
      small.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with ω orb aa gg hh e sm
  have ba := norm_le_card t0 (fun i j => (aa.2 i j).1)
  have ia := norm_le_card t0 (fun i j => (aa.2 i j).2)
  have ig := norm_le_card t0 (fun i j => (gg.2 i j).2)
  have diff := norm_le_card (g := g ω - h ω) (Real.exp_pos _).le e
  have rel : ‖(g ω * X.frame ω)⁻¹ * (h ω * X.frame ω) - 1‖ ≤
      a * Real.exp (-D * S.K.height ω) := by
    let n := (Nat.card I : ℝ)
    apply (relative_frame_le gg.1 aa.1 _).trans
    calc
      _ ≤ (n*T)*(n*T)*(n*Real.exp (-D * S.K.height ω))*(n*T) := by
        dsimp [n]
        gcongr
      _ = _ := by dsimp [n,a]; ring
  refine (Direct.estimate orb (gg.1.mul aa.1) (hh.1.mul aa.1) (rel.trans sm)).trans ?_
  refine (mul_le_mul_of_nonneg_left rel (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg,add_mul,Real.exp_add]
  dsimp [a]
  ring

variable [StateSpace.ComplexFacts]

include r lt fa fg fh close in
lemma Ready.out : (X.total.wire g).sq (X.total.wire h) = 0 := by
  rw [← (r.result X (fg.2.mono fun _ e => e.1)).sq
    (r.result X (fh.2.mono fun _ e => e.1)), BandFamily.sq, B.eval_eq_zero_iff]
  have small := (Real.tendsto_exp_atBot.comp
    (S.K.grows.const_mul_atTop_of_neg
      (sub_neg.mpr ((le_max_left _ _).trans_lt lt)))).const_mul
      (2 * ((Nat.card I : ℝ)^4 * T^3))
  rw [mul_zero] at small
  have z := squeeze_zero' (.of_forall fun _ => dist_nonneg) (r.blink X lt fa fg fh close) small
  simpa using (Batch.VanishingBatch.weight (B := B)).mul (z.pow 2)

variable [StateSpace.TensorFacts] [StateSpace.ActBlockLaw]

omit [Direct] in
include r in
lemma Ready.total_mem : X.total ∈ Set.Icc (S.bottom I) (S.top I) := by
  rw [r.both X,← r.axes.sup]
  exact ⟨(r.part X _).1.trans le_sup_left,sup_le_sup (r.part X _).2 (r.part X _).2⟩

omit [Direct] in
include r in
lemma Ready.wire_mem (cg : Clear S.K (matrixGerm B.U g)) {x}
    (hx : x ∈ Set.Icc (S.bottom I) (S.top I)) :
    x.wire g ∈ Set.Icc (S.bottom I) (S.top I) := by
  rw [← jack_flicker cg.unit, ← r.jack_bottom cg, ← r.jack_top cg]
  exact ⟨(actByGerm _).monotone hx.1,(actByGerm _).monotone hx.2⟩

variable [Lens]

omit [Direct] [StateSpace.ActBlockLaw] [StateSpace.ComplexFacts] [DecidableEq I] in
include p in
lemma Pitched.separate {x y} (hx : x ∈ Set.Icc (S.bottom I) (S.top I))
    (hy : y ∈ Set.Icc (S.bottom I) (S.top I))
    (z : x.sq y = 0) : x = y := by
  let J := Region.macro S.K (-Grid.radius S.N) (Grid.radius S.N)
  have box : B.Box J (-Grid.radius S.N) (Grid.radius S.N) :=
    p.trace.macro_box (neg_le_self (by unfold Grid.radius; positivity))
  have d : (S.bottom I).Resolved (S.top I) J :=
    .cfamily fun _ => p.built.resolved box le_rfl le_rfl
  have eq : x.onBand J = y.onBand J := by
    let := box.narrow (I × Bool)
    apply (Obj.sq_eq_zero_iff_of_mass_le (B.mass_eq _).le).mp
    exact le_antisymm ((restrict_sq_le ..).trans_eq z) (Obj.sq_ge_zero ..)
  exact ((d.le_iff hx hy).mp eq.le).antisymm ((d.le_iff hy hx).mp eq.ge)

include p lt fa fg fh close in
lemma Pitched.out : X.total.wire g = X.total.wire h :=
  p.separate
    (p.wire_mem (fg.clear _) (p.total_mem X))
    (p.wire_mem (fh.clear _) (p.total_mem X))
    (p.toReady.out X lt fa fg fh close)

end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
