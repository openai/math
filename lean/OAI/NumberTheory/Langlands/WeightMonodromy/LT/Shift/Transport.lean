module

import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Run
import OAI.NumberTheory.Langlands.SessionTurn

/-! Transport of greedy norms via rolling the motion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open Panel _root_.Filter Real
open scoped Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {I J : Type} [Fintype I] [Fintype J] {τ : Type} {U : UFrame τ}
variable {b B A : ℝ} {e : τ → ℝ}

namespace Run

variable (t : ∀ n, Trial K I J b B A (e n)) (he : Tendsto e U.f (𝓝 0))

def pad (r : Tracks t) (i : I) (n) (a : ((t n).low i).ι) : Reading ((t n).Ω × (t n).Ξ) :=
  (r n i a).prod ⊥

variable [EvalAPI] [Session.API]

include he

lemma image_eq (r : Tracks t) (i) :
    image U t r i = (outer U t).eval (fun n => ((t n).low i).map)
      (fun n a => (pad t r i n a).point) := by
  have co : (outer U t).Clean (fun n => ((t n).low i).map) := low t he i
  refine ((active U t).spec.rep_eval (low t he i)
    ((inner_bound U t).pos (fun n => r n i))).unique ?_
  have e (n) : ((active U t).P n).eval ((t n).low i).map (fun a => (r n i a).point) =
      ((outer U t).P n).eval ((t n).low i).map (fun a => (pad t r i n a).point) := by
    simp only [pad, Reading.point_prod, Reading.point_bot]
    exact ((outer U t).P n).eval_left ..
  rw [funext e]
  exact (outer U t).spec.rep_eval co ((outer_bound U t).pos _)

abbrev Sample := ∀ n, (t n).motion.ι → (t n).motion.G

def raw (s : Sample t) (i n a) :=
  (t n).motion.kick i a (s n ((t n).motion.slot i a))

def rolled (U : UFrame τ) (s : Sample t) (i) :=
  (outer U t).eval (fun n => ((t n).low i).map)
    (fun n a => (raw t s i n a).point)

variable [Session.Moves] [BookAPI]

lemma endpoint {j} (s : Sample t)
    (μ : ∀ n, FinLaw ((t n).motion.ι → (t n).motion.G))
    (hs : ∀ᶠ n in U.f, s n ∈ (μ n).support)
    {r : Tracks t}
    (h : ∀ n, Meets (t n).p.panel.rate ((t n).high j) (fun i => (t n).edge i j)
      (t n).motion (μ n) (r n)) (l : List I) :
    dist (pile (image U t r) l) 0 = dist (pile (rolled t U s) l) 0 := by
  choose d hd using h
  let S := outer U t
  have oh := outer_bound U t
  have ch : S.Clean (fun n => ((t n).high j).map) := high t he j
  let f := S.turn (fun n => ((t n).high j).map) d
  have hf := S.ops.turn ch d
  have eq (i) : f (rolled t U s i) = image U t r i := by
    have cl : S.Clean (fun n => ((t n).low i).map) := low t he i
    have ce : S.Clean (fun n => ((t n).edge i j).map) := edge t he i j
    unfold f
    rw [rolled, image_eq t he,
      ← S.ops.turn_refines ce ch (snd t he i j) d,
      ← S.spec.refines ce cl (fst t he i j) (oh.pos (raw t s i)),
      ← S.spec.refines ce cl (fst t he i j) (oh.pos (pad t r i))]
    simp only [Function.comp_def]
    rw [S.ops.turn_eval ce (oh.pos _)]
    simp only [← Reading.point_comap]
    have limit : Tendsto (fun n => 400 * e n) U.f (𝓝 0) := by simpa using he.const_mul 400
    refine close limit ce (oh.pos _) (oh.pos _) ?_
    filter_upwards [hs] with n hn
    rintro ⟨a, c⟩ hp Y
    apply ((t n).sparse Y ..).trans
    rw [book_rate, ← mul_assoc, mul_comm (200:ℝ) (len _ Y), mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((len _).nonneg _)
    unfold raw pad
    linear_combination 200 * hd n _ hn i a c hp + 200 * (t n).rate
  have ep : f (pile (rolled t U s) l) = pile (image U t r) l := by
    induction l with
    | nil => exact hf.zero
    | cons i l ih =>
      dsimp only [f] at *
      rw [pile_cons, pile_cons, hf.add, eq, ih]
  rw [← ep]
  exact (congrArg (dist (f _)) hf.zero.symm).trans (hf.isometry.dist_eq ..)

class PileLimit : Prop where
  zero {τ : Type} {U : UFrame τ} (c : CutSeq.{0, 0} U) : c.lim.Rep (fun _ => 0) 0
  add {τ : Type} {U : UFrame τ} (c : CutSeq.{0, 0} U) {x y v w} :
    c.lim.Rep x v → c.lim.Rep y w → c.lim.Rep (fun n => coneAdd (x n) (y n)) (coneAdd v w)

variable [PileLimit]

def played (n) (s : (t n).motion.ι → (t n).motion.G) (i) :=
  (t n).p.panel.eval ((t n).low i).map (fun a =>
    ((t n).motion.kick i a (s ((t n).motion.slot i a))).point)

omit [EvalAPI] [Session.Moves] [BookAPI] in
lemma played_limit (l : List I) (s : Sample t) :
    Tendsto (fun n => dist (pile (played t n (s n)) l) 0) U.f
      (𝓝 (dist (pile (rolled t U s) l) 0)) := by
  let S := outer U t
  have rep : S.cuts.lim.Rep (fun n => pile (played t n (s n)) l) (pile (rolled t U s) l) := by
    induction l with
    | nil => exact PileLimit.zero _
    | cons i l ih =>
      have cl : S.Clean (fun n => ((t n).low i).map) := low t he i
      exact PileLimit.add _ (S.spec.rep_eval cl ((outer_bound U t).pos (raw t s i))) ih
  simpa only [Pi.one_apply, one_mul, ← Score2.pairing_eq, pairing_self,
    Real.sqrt_sq dist_nonneg] using rep.moment.sqrt

open RankMotion

omit he [EvalAPI] [Session.API] [Session.Moves] [BookAPI] [PileLimit] in
private lemma pick {V : τ → Type} {a b : ∀ n, FinLaw (V n)} {p : ∀ n, V n → V n → Prop}
    (h : ∀ᶠ n in U.f, ∃ x ∈ (a n).support, ∃ y ∈ (b n).support, p n x y) :
    ∃ x y : ∀ n, V n, (∀ᶠ n in U.f, x n ∈ (a n).support) ∧
      (∀ᶠ n in U.f, y n ∈ (b n).support) ∧ ∀ᶠ n in U.f, p n (x n) (y n) := by
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp h
  have h' (n) : ∃ x y, n ∈ s → x ∈ (a n).support ∧ y ∈ (b n).support ∧ p n x y := by
    by_cases hn : n ∈ s
    · obtain ⟨x, hx, y, hy, e⟩ := h n hn
      exact ⟨x, y, fun _ => ⟨hx, hy, e⟩⟩
    obtain ⟨x, _⟩ := (a n).support_nonempty
    exact ⟨x, x, fun e => (hn e).elim⟩
  choose x y hxy using h'
  exact ⟨x, y, (eventually_mem_set.mpr hs).mono fun n hn => (hxy n hn).1,
    (eventually_mem_set.mpr hs).mono fun n hn => (hxy n hn).2.1,
    (eventually_mem_set.mpr hs).mono fun n hn => (hxy n hn).2.2⟩

theorem transport [Nonempty J] (mirror : ∀ n, Corner.Mirrors (t n).p.panel)
    (pair : PairMobility) (l : List I) :
    dist (pile (image U t (fun n => (t n).x)) l) 0 ≤
    dist (pile (image U t (fun n => (t n).y)) l) 0 := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [pile_nil, pile_nil]
  apply le_of_forall_pos_le_add
  intro ε hε
  let H := 1000 * √A
  obtain ⟨k, pk, budget⟩ : ∃ k : ℝ, 0 < k ∧ ε/2 + 2*l.length * (H^2/k) ≤ ε :=
    ((eventually_gt_atTop (0:ℝ)).and
      (((tendsto_const_nhds (x := ε/2)).add
        ((tendsto_const_nhds.div_atTop (a := H^2) tendsto_id).const_mul (2*l.length:ℝ))).eventually
          (ge_mem_nhds (by linarith only [hε])))).exists
  obtain ⟨δ, pd, acc⟩ := pair pk.le l.length ((ε/2)^2) (by positivity)
  have samples : ∀ᶠ n in U.f, ∃ s ∈ (t n).motion.μ.support, ∃ r ∈ (t n).motion.ν.support,
      dist (pile (played t n s) l) 0 ≤ dist (pile (played t n r) l) 0 + ε := by
    filter_upwards [he.eventually (ge_mem_nhds (show 0 < δ/18 by positivity)),
      he.eventually (ge_mem_nhds zero_lt_one)] with n hδ h1
    let P := (t n).p.panel
    let M := (t n).motion
    have norm : len _ (P.J.obj (t n).p.X) = 1 := (P.len_J _).trans (t n).norm
    have ht : M.t ≤ δ := M.small.trans (hδ.trans (by linarith only [pd]))
    have res := sample_pile (A := panelAction P _ M.σ) (η := δ) (H := H)
      l hl pk (half_pos hε) (abs_of_pos pd).le acc norm M.close ht (played t n) rfl
    obtain ⟨s, hs, r, hr, low⟩ := res
      (fun i => mobile (η := δ) (σ := M.σ) P (mirror n) (M.slot i) (M.rep i)
        (by have d := ((t n).cleanLow i).trans hδ; exact (le_div_iff₀' (by norm_num : (0:ℝ)<18)).mp d) pk.le
        (fun a g => (M.kick i a g).point) (fun _ _ _ => by rw [← Reading.point_comap, M.shift]))
      (fun s i => by
        apply P.evalSpec.thin (η := 1)
        · exact ⟨zero_lt_one, le_rfl, by rw [(t n).norm]; norm_num,
            (((t n).cleanLow i).trans h1).trans (one_pow _).ge⟩
        · exact ⟨sqrt_nonneg _, fun a =>
            (outer_bound U t).bound n _ (read_bound _)⟩)
    exact ⟨s, hs, r, hr, low.trans (add_le_add le_rfl budget)⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := pick samples
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [endpoint t he x _ hx (fun n => (t n).nearBefore j),
    endpoint t he y _ hy (fun n => (t n).nearAfter j)]
  exact le_of_tendsto_of_tendsto (played_limit t he l x)
    ((played_limit t he l y).add_const ε) hxy

end Run

def Geometry :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {b B : ℝ} (A : ℝ), B < Fintype.card I * b → Barrier K I J b B A

theorem geometry [EvalAPI] [BookAPI] [Session.API] [Session.Moves] [Session.FrameAPI]
    [Run.PileLimit]
    (mirror : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω]
      {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      [Abel D] [Measured D] [LengthComplete D]
      (P : Panel Ω C D), Corner.Mirrors P)
    (pair : RankMotion.PairMobility) : Geometry := by
  intro K _ _ _ I J _ _ _ _ b B A small
  unfold Barrier
  by_contra none
  obtain ⟨e, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h (n) : Nonempty (Trial K I J b B A (e n)) := by
    by_contra h; exact none ⟨_, pos n, fun t => h ⟨t⟩⟩
  let t := fun n => (h n).some
  have he := lim.mono_left UFrame.omega_le_atTop
  exact small.not_ge (Run.minimum t he (Run.transport t he (fun _ => mirror _) pair))

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
