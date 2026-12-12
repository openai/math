module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.RegisterSynchronization
import OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps

/-!
# Tripod comparisons

Combine finitely many elementary comparison configurations to obtain the approximations
used in the four-point inequality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

/-- Three marks. -/
inductive Mark
  | left | right | mid

/-- Frames: a subject, a seat at each mark, and a double
of subject & seat at each mark. -/
inductive Shot
  | star
  | seat (m : Mark)
  | alt (m : Mark)
  | chair (m : Mark)

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

variable (b : MeasurementData s) (P : OperatorAdmissibility s.f) (ε : ℝ)

structure Pose {R : Rack} (k : RegisterAccess X R)
    (z : Family s.f b.E R) (A : PairedOperator s.f R)
    (strict : Prop) (u v r : Frame s X) where
  /-- Stand-in actor / mixed command -/
  G : PairedOperator s.f R
  ok : P.arc.ok G
  same : strict → P.same.ok G
  sync : RegistersAgree b k ε v (play G z)
  /-- Seat -/
  a : Family s.f b.E R
  seat : RegistersAgree b k 0 u a
  admissiblePair : b.H.admissiblePair _ a
  /-- Double of seat -/
  c : Family s.f b.E R
  chair : RegistersAgree b k 0 r c
  warm : b.H.admissiblePair _ c
  /-- Bridge -/
  D : PairedOperator s.f R
  okD : P.arc.ok D
  loc : A.EventuallyEqLocal (D * G)
  turn : Close ε (play D c) a

structure Photo (x : Shot → Frame s X) where
  R : Rack
  k : RegisterAccess X R
  z : Family s.f b.E R
  admissiblePair : b.H.admissiblePair _ z
  A : PairedOperator s.f R
  ok : P.arc.ok A
  sync : RegistersAgree b k ε (x .star) (play A z)
  pose (m : Mark) : Pose X b P ε k z A (m = .mid)
    (x (.seat m)) (x (.alt m)) (x (.chair m))

def Sharp (x : Shot → Frame s X) :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Photo X b P ε x)

namespace Sharp

lemma cold (slim : Slim s X) :
    Sharp X b P (fun _ => LimitState.anchor s.batch _ 0) := by
  intro ε he
  let M := bandRack X
  let z := project b M M (fun i => StateLimit.cold (b.engine i) _)
  have size : j.plan.Sized M :=
    j.plan.sized_bandRack_of_block X (s.f.sized_block X slim)
  have admissiblePair : b.H.admissiblePair _ z := b.H.pack (b.H.cold size) (b.H.cold size)
  have seat : RegistersAgree b (basic X M) 0 (LimitState.anchor s.batch _ 0) z :=
    sync_basic (b.records_cold X) (.zero _)
  have star : RegistersAgree b (basic X M) ε (LimitState.anchor s.batch _ 0) (play 1 z) := by
    rw [play_one]
    exact sync_basic (b.records_cold X) ((Close.zero _).weaken he.le)
  refine ⟨⟨_, basic X M, z, admissiblePair, 1, P.arc.one, star, fun _ =>
    ⟨1, P.arc.one, fun _ => P.same.one, star, z, seat, admissiblePair, z, seat, admissiblePair,
      1, P.arc.one, ?_, ?_⟩⟩⟩
  · rw [one_mul]
    exact .of_forall fun _ => .of_forall fun _ => rfl
  · rw [play_one]
    exact (Close.zero _).weaken he.le

variable {b P X}
variable {x : Shot → Frame s X}

lemma relabel (h : Sharp X b P x) (e : ∀ n, X n ≃ Y n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    Sharp Y b P (fun t => (x t).relabel (fun i => e (s.f.n i))) := by
  intro ε hε
  obtain ⟨p⟩ := h ε hε
  exact ⟨{ p with
    k := p.k.relabel Y e
    sync := p.sync.relabel Y e he
    pose := fun m => { p.pose m with
      sync := (p.pose m).sync.relabel Y e he
      seat := (p.pose m).seat.relabel Y e he
      chair := (p.pose m).chair.relabel Y e he } }⟩

variable {Y}

lemma pack {y} (h : Sharp X b P x) (g : Sharp Y b P y) :
    Sharp (fun n => X n × Y n) b P (fun t => (x t).pack (y t)) := by
  intro ε hε
  obtain ⟨p⟩ := h _ (half_pos hε)
  obtain ⟨q⟩ := g _ (half_pos hε)
  rw [← add_halves ε]
  refine ⟨{
    R := p.R.prod q.R
    k := p.k.pack q.k
    z := p.z.pack q.z
    admissiblePair := b.H.pack p.admissiblePair q.admissiblePair
    A := p.A.par q.A
    ok := P.arc.par p.ok q.ok
    sync := by rw [play_par]; exact p.sync.pack q.sync
    pose := fun m => ?_
  }⟩
  let i := p.pose m
  let j := q.pose m
  refine {
    G := i.G.par j.G
    ok := P.arc.par i.ok j.ok
    same := fun h => P.same.par (i.same h) (j.same h)
    sync := by rw [play_par]; exact i.sync.pack j.sync
    a := i.a.pack j.a
    seat := by simpa only [zero_add] using i.seat.pack j.seat
    admissiblePair := b.H.pack i.admissiblePair j.admissiblePair
    c := i.c.pack j.c
    chair := by simpa only [zero_add] using i.chair.pack j.chair
    warm := b.H.pack i.warm j.warm
    D := i.D.par j.D
    okD := P.arc.par i.okD j.okD
    loc := ?_
    turn := by rw [play_par]; exact i.turn.pack j.turn
  }
  rw [PairedOperator.par_mul_par]
  filter_upwards [i.loc, j.loc] with _ hi hj
  filter_upwards [hi, hj] with _ hi hj
  rw [PairedOperator.loc_par, PairedOperator.loc_par, hi, hj]

lemma pi {J : Type} [fj : Fintype J] [de : DecidableEq J]
    {f : J → Shot → Frame s X} (h : ∀ k, Sharp X b P (f k)) :
    Sharp (fun n => J → X n) b P (fun t => LimitState.packPi (fun k => f k t)) := by
  revert de f
  induction J, fj using nary_induction with
  | empty J =>
    intro de f h
    have slim : Slim s (fun n => J → X n) := by
      refine ⟨0, .of_forall fun i => ?_⟩
      rw [width_fiber_pi, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    convert cold _ b P slim using 1
    funext t
    rw [← LimitState.packPi_anchor, LimitState.packPi_inj]
    exact fun k => isEmptyElim k
  | @peel J _ di i ih =>
    intro de f h
    obtain rfl : di = de := Subsingleton.elim ..
    rw [funext (fun t => LimitState.packPi_splitAt (fun k => f k t) i)]
    exact ((h i).pack (ih (f := fun k => f k) fun k => h k)).relabel _
      (fun n => (peelAdd i (fun _ => X n)).symm.toEquiv) (.addEquiv _)

end Sharp

omit [Recenter.Laws] in
lemma Slim.pi {X : ℕ → Type} [∀ n, Alphabet (X n)]
    (h : Slim s X) (J : Type) [Fintype J] : Slim s (fun n => J → X n) := by
  obtain ⟨W,h⟩ := h
  refine ⟨∑ _ : J, W, h.mono fun i hi => ?_⟩
  rw [width_fiber_pi, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
