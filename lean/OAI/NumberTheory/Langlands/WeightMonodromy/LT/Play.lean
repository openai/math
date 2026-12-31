module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tracks
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Replay
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Cycle
import OAI.NumberTheory.Langlands.Panel.PanelRelabel

/-!
# Playing an incidence diagram

Evaluate all the tracks, signal tokens and joint. With both
lane and token fees small, this will force strong opposition,
incompatible with the joint's prefix information.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable (c : Codec E K) (R : Rows G K) (φ : G)

open Panel

local notation "I" => Option (Fin (lag R φ))
local notation "r" => (Fintype.card R.ι : ℝ)
local notation "m" => ((lag R φ : ℝ) + 1)

structure Diagram (X : C) (k n j : ℕ) (η ε δ L H : ℝ) where
  lenX : len C X = 1
  ι : Type
  [fin : Fintype ι]
  height : ℕ
  grade : Grading X X (Fin height)
  g : R.ι → ι → G
  col : Placed R k R.col g
  slot : R.ι → Layout X ι
  fine (a) : (slot a).Fine (η ^ 2)
  u : R.ι → ι → G
  row : Placed R k R.row u
  line : R.ι → Split X ι
  line' : R.ι → Split X ι
  reads (d) : grade.Copies (len C) (line d).layout (line' d).layout (η ^ 4)
  lane (a d) : Coupled c R n η (slot a) (line d).layout (g a) (u d) L L ε
  h : ι → G
  cell : I → Split X ι
  cell' : I → Split X ι
  lifts (i) : grade.Copies (len C) (cell i).layout (cell' i).layout (η ^ 4)
  joint : Split X ι
  aligned (i) : joint.layout.Aligns (len C) (cell' i).layout (η ^ 4)
  fee : I → R.ι → ℝ
  fee_sum (i) : (∑ a, fee i a) ≤ r * (ε + i.elim δ (fun _ => 0))
  token (a i) : Coupled c R n η (slot a) (cell i).layout (g a)
    (fun l => φ ^ step j i * h l) L (budget L H i) (fee i a)

attribute [instance] Diagram.fin

/-- Ready diagram with replay. -/
structure Play (X : C) (k n j : ℕ) (η ε δ L H : ℝ) (b p : ℕ) (cost A : ℝ)
    (P : Panel (Marked R φ n p) C D)
    extends Diagram c R φ X k n j η ε δ L H where
  sparse : P.Sparse
  ready : Ready c R P.left k b L ε A η
  repair : P.rate * √(200 * (1 + 2*cost) * (b * bps K)) ≤ ε
  short : p ≤ b
  data : 1 - ε ≤ P.rate * (p * bps K)
  replay : Replay c R φ ready.bn j p L H cost

namespace Play

variable {c R φ} {X : C} {k n j b p : ℕ} {η ε δ L H cost A : ℝ}
  {P : Panel (Marked R φ n p) C D}
  (s : Play c R φ X k n j η ε δ L H b p cost A P)

local notation "Flag" => Score2 (Sb (P.J X))

def x (a : R.ι) : Flag := low c R P.left s.ready.bn (s.slot a) (s.g a)

/-- Highs plus back. -/
def y : Option R.ι → Flag
  | none => back R P.left X
  | some d => high c R P.left s.ready.bn (s.line d).layout (s.u d)

def z (i : I) : Flag := P.eval (s.cell i).layout (fun l => s.replay.token (s.h l) i)

def band (f : Finset I) : Flag := P.eval s.joint.layout (fun l => s.replay.band (s.h l) f)

def front : Flag := stop c R P.left X s.ready.bn

def lift : Flag → Flag := P.action s.grade

include s

omit [LengthComplete C] in
lemma tidy (S : Split X s.ι) : S.layout.Fine η :=
  s.ready.fine (s.ready.split s.lenX S)

lemma lo (v) : (∑ a, pairing (s.x a) v) + pairing s.front v ≤ ε * dist v 0 :=
  s.ready.low_support s.fine s.col v

omit [LengthComplete C] in
lemma load_le : P.rate * (p * bps K) ≤ 1 := by
  have := bps_pos (K := K)
  apply le_trans _ s.ready.unit.le
  rw [rate_left]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast s.short) this.le) P.rate_nonneg

omit [LengthComplete C] in
lemma calm (i) : P.Calm (fun l => s.replay.token (s.h l) i) A := by
  refine Calm.mono ⟨zero_le_one, fun l => ?_⟩ s.ready.one
  rw [amp_le_iff, s.replay.token_energy, one_pow]
  exact ⟨zero_le_one, s.load_le⟩

variable [BookAPI] [EvalAPI]

lemma band_norm (f) : dist (s.band f) 0 ≤ √(f.card : ℝ) := by
  apply P.eval_split_norm _ _ s.lenX.le
  refine ⟨sqrt_nonneg _, fun l => ?_⟩
  rw [amp_le_iff, s.replay.band_energy, mul_left_comm, sq_sqrt (by positivity)]
  exact ⟨sqrt_nonneg _, mul_le_of_le_one_right (by positivity) s.load_le⟩

lemma band_pair : 1 - ε ≤ pairing s.front (s.band Finset.univ) := by
  rw [front, stop, book_left_apply, Book.left_apply, ← P.evalSpec.split_const s.joint]
  refine s.data.trans ?_
  rw [← one_mul (P.rate * _), ← s.lenX]
  refine P.eval_split_pair_ge _ _ _ (fun l Y => ?_)
  rw [← mul_assoc, ← book_rate]
  exact s.replay.band_pair _ _

lemma lane_cross : r - (r * (2*ε) + r * (r * (36*ε))) ≤
    ∑ d, ∑ a, pairing (s.x a) (s.y d) := by
  rw [Fintype.sum_option]
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun a _ =>
    s.ready.pair_back (s.ready.fine (s.fine a)) s.lenX (s.g a))
    (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun a _ =>
      (abs_le.mp (s.ready.pair_lane (s.ready.fine (s.fine a))
        (s.tidy _) (s.lane a d))).1))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma signal_lane (i a) :
    |pairing (s.x a) (s.z i)| ≤ 18*ε + s.fee i a := by
  rw [x, low, P.eval_left]
  obtain ⟨W, good, hW, fst, snd, bad, cheap⟩ := s.token a i
  refine (P.eval_pair_bad hW (s.ready.fine (s.fine a)) (s.tidy _) fst snd (A := A) ?_
    (s.calm i) s.ready.pos.le zero_le_one bad (fun q Y => ?_) (fun q Y h => ?_)).trans
      (by linarith [s.ready.toll])
  · refine ⟨s.ready.cap.nonneg, fun l => ?_⟩
    rw [← amp_left]
    exact s.ready.cap.amp (neg_bound _)
  · rw [← Book.left_apply]
    refine (s.replay.signal_bound _ s.short _ _ _).trans ?_
    have e := s.ready.unit
    rw [rate_left] at e
    rw [book_rate, mul_assoc, e]
    exact mul_le_mul_of_nonneg_left (by linarith [s.ready.pos]) ((len C).nonneg _)
  · rw [← Book.left_apply]
    refine (s.replay.signal_good _ (s.sparse Y) (cheap q h)).trans ?_
    rw [book_rate, mul_assoc]
    exact mul_le_mul_of_nonneg_left s.repair ((len C).nonneg _)

lemma signal_cross :
    -(r*δ) - m * (r * (19*ε)) ≤ ∑ i, ∑ a, pairing (s.x a) (s.z i) := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => show
    -(r * (18*ε) + r * (ε + i.elim δ (fun _ => 0))) ≤ _ from
    le_trans ?_ (Finset.sum_le_sum fun a _ => (abs_le.mp (s.signal_lane i a)).1))
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add le_rfl (s.fee_sum i)

omit [LengthComplete C] s [BookAPI] [EvalAPI] in
private lemma pair_err {u v : Flag} {F : ℝ} (h : dist u v ≤ F) (w : Flag) :
    pairing u w ≤ pairing v w + F * dist w 0 :=
  sub_le_iff_le_add'.mp ((abs_le.mp (abs_pairing_sub_le u v w)).2.trans
    (mul_le_mul_of_nonneg_right h dist_nonneg))

variable [CopyAPI]

omit [BookAPI] in
lemma hi (v) : (∑ d, pairing (s.lift (s.y d)) v) + pairing s.front v ≤
    (r+2)*ε * dist v 0 := by
  rw [Fintype.sum_option]
  have e : dist (s.lift (s.y none)) (back R P.left X) ≤ ε := by
    have t := P.left.action_eval s.grade (s.tidy _) (s.tidy _) (s.lifts none)
      (P.left.calm_const s.ready.cap.back)
    rw [P.left.evalSpec.split_const, P.left.evalSpec.split_const] at t
    exact t.trans s.ready.copy
  have d (i) : dist (s.lift (s.y (some i)))
      (high c R P.left s.ready.bn (s.line' i).layout (s.u i)) ≤ ε :=
    (P.left.action_eval s.grade (s.tidy _) (s.tidy _) (s.reads i)
      (s.ready.cap.calm_high c s.ready.bn (s.u i))).trans s.ready.copy
  refine (add_le_add (add_le_add (pair_err e _) (Finset.sum_le_sum fun i _ =>
    pair_err (d i) _)) le_rfl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, front]
  linear_combination s.ready.high_support (fun i => s.ready.split s.lenX (s.line' i)) s.row v

lemma chorus (f : Finset I) (v) :
    (∑ i ∈ f, pairing (s.lift (s.z i)) v) ≤
      pairing (s.band f) v + (f.card * (2*ε)) * dist v 0 := by
  induction f using Finset.induction_on with
  | empty =>
    have e : s.band ∅ = 0 := by simpa using s.band_norm ∅
    simp [e]
  | @insert i f hi ih =>
    let token l := s.replay.token (s.h l) i
    let u := P.eval s.joint.layout token
    have e : coneAdd u (s.band f) = s.band (insert i f) :=
      P.eval_split_add _ _ _ _ (fun l Y => (s.replay.band_insert _ _ hi).symm)
    have d : dist (s.lift (s.z i)) u ≤ 2*ε := by
      rw [two_mul]
      refine (dist_triangle ..).trans (add_le_add
        ((P.action_eval s.grade (s.tidy _) (s.tidy _) (s.lifts i) (s.calm i)).trans
          s.ready.copy) ?_)
      rw [dist_comm]
      exact (P.eval_aligns (s.tidy _) (s.tidy _) (s.aligned i) (s.calm i)).trans s.ready.copy
    rw [← e, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    push_cast
    linear_combination ih + pair_err d v + pairing_coneAdd_ge u (s.band f) v


omit s

/-- Smallness criterion. -/
def ThinGap (R : Rows G K) (φ : G) (δ ε : ℝ) : Prop :=
  let a := (Fintype.card R.ι : ℝ)
  let h := (lag R φ : ℝ) + 1
  ∃ u > 0, ε ≤ u ∧ (a+2)*ε ≤ u ∧ h*(2*ε) ≤ u ∧
    a*(2*ε) + a*(a*(36*ε)) ≤ u ∧ h*(a*(19*ε)) ≤ u ∧
    a*δ + jointErr u (√a) (√h) < 1 - ε

open _root_.Filter Topology

omit [BookAPI] [EvalAPI] [CopyAPI] [LocalFld K] [IsUltrametricDist K] in
theorem exists_thin (h : r*δ < 1) : ∃ ε > 0, ThinGap R φ δ ε := by
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), r*δ + jointErr u (√r) (√m) < 1 :=
    (show Continuous (fun u => r*δ + jointErr u (√r) (√m)) by unfold jointErr; fun_prop)
      |>.continuousAt |>.continuousWithinAt |>.eventually
        (gt_mem_nhds (by simpa [jointErr]))
  obtain ⟨u, hu, t⟩ := (eventually_mem_nhdsWithin.and ev).exists
  replace hu : 0 < u := hu
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ThinGap R φ δ ε := by
    unfold ThinGap
    refine (eventually_and.mpr ?_).mono (fun _ e => ⟨u, hu, e⟩)
    have lt {f g : ℝ → ℝ} (h : f 0 < g 0) (hf : Continuous f) (hg : Continuous g) :=
      (Filter.Eventually.filter_mono (show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds)
         (hf.continuousAt.eventually_lt hg.continuousAt h))
    have le {f g : ℝ → ℝ} (h : f 0 < g 0) (hf : Continuous f) (hg : Continuous g) :=
      (lt h hf hg).mono (fun _ => le_of_lt)
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | apply le | apply lt
    all_goals first | fun_prop | simpa
  exact (eventually_mem_nhdsWithin.and this).exists

include s

theorem impossible (gap : ThinGap R φ δ ε) : False := by
  obtain ⟨u, hu, h₁, h₂, h₃, h₄, h₅, t⟩ := gap
  have e : dist s.front 0 ^ 2 = r := s.ready.energy s.lenX
  have w : ((Finset.univ : Finset I).card : ℝ) = m := by simp
  refine not_lt_of_ge (s.band_pair.trans ((joint_test s.x s.y s.z s.lift
    (P.action_norm _) (P.action_pair _) s.front _ hu
    (fun v => (s.lo v).trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg))
    (fun v => (s.hi v).trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg))
    (fun v => ?_) ?_ (loss := r*δ) ?_).trans ?_)) t
  · refine (s.chorus Finset.univ v).trans ?_
    rw [w]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ dist_nonneg)
  · rw [e]
    exact (sub_le_sub_left h₄ _).trans s.lane_cross
  · exact (sub_le_sub_left h₅ _).trans s.signal_cross
  · have jn := s.band_norm Finset.univ
    rw [w] at jn
    have : √r = dist s.front 0 := by rw [← e, sqrt_sq dist_nonneg]
    rw [this]
    unfold jointErr
    gcongr

end Play
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
