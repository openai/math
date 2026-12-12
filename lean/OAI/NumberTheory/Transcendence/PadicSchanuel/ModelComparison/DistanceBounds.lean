module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.TripodComparisons

/-!
# Distance estimates for compared measurements

Transfer a four-point configuration to the finite-place model. Compare its squared
distances and obtain the sharp inequality for the arc and common measurements.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable {X : ℕ → Type}
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]

variable {b : MeasurementData s} {P : OperatorAdmissibility s.f} {θ : s.f.I → Phases}
variable {ε δ : ℝ}

section
variable {R : Rack} (F : AdmissibleDistanceComparison P b.H () θ R)
variable {g h : PairedOperator s.f R} {x y : Family s.f b.E R}

omit [Recenter.Laws] in
private lemma bound_close
    (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hc : Close ε (play g x) (play h y)) :
    dist (F.pt g x) (F.pt h y) ≤ ε :=
  le_of_forall_pos_le_add fun a ha => by
    obtain ⟨i,hc,hi⟩ := (hc.and (F.contract hg hh hx hy a ha)).exists
    exact hi.trans (add_le_add (hc () (θ i)) le_rfl)

variable (slim : Slim s X) {k : RegisterAccess X R} {u v : Frame s X}
include slim

private lemma upper
    (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k ε u (play g x)) (hv : RegistersAgree b k δ v (play h y)) :
    dist (F.pt g x) (F.pt h y) ≤ rad (u.sq v) + (ε + δ) := by
  obtain ⟨d,hd,l⟩ := hu.sound slim hv
  refine le_of_forall_pos_le_add fun a ha =>
    ge_of_tendsto ((hd.add_const _).add_const _) ?_
  filter_upwards [l, F.contract hg hh hx hy a ha] with i li hi
  refine hi.trans (add_le_add ?_ le_rfl)
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (li (θ i)))

private lemma lower
    (hg : P.same.ok g) (hh : P.same.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k ε u (play g x)) (hv : RegistersAgree b k δ v (play h y)) :
    rad (u.sq v) ≤ dist (F.pt g x) (F.pt h y) + (ε + δ) := by
  obtain ⟨d,hd,l⟩ := hu.sound slim hv
  refine le_of_tendsto_of_tendsto hd ((F.detect hg hh hx hy).add_const _) ?_
  filter_upwards [l] with i li
  specialize li (θ i)
  rw [dist_comm, Real.dist_eq] at li
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans li)

private lemma exact_sq
    (hg : P.same.ok g) (hh : P.same.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k 0 u (play g x)) (hv : RegistersAgree b k 0 v (play h y)) :
    u.sq v = algebraMap ℝ _ (dist (F.pt g x) (F.pt h y) ^ 2) := by
  have a := upper F slim (P.incl hg) (P.incl hh) hx hy hu hv
  have b := lower F slim hg hh hx hy hu hv
  simp only [add_zero] at a b
  rw [le_antisymm a b]
  exact hu.clear slim hv

end

/-- Stand-in squared distance. -/
public abbrev bill (x : Shot → Frame s X) (m : Mark) :=
  (x (.alt m)).sq (x (.chair m))

variable {x : Shot → Frame s X}

namespace Photo

variable (t : Photo X b P ε x) (F : AdmissibleDistanceComparison P b.H () θ t.R)
variable (slim : Slim s X)

private abbrev star := F.pt t.A t.z
private abbrev sit (m : Mark) := F.pt 1 (t.pose m).a

variable (m : Mark)

private lemma seat :
    RegistersAgree b t.k 0 (x (.seat m)) (play 1 (t.pose m).a) := by
  rw [play_one]; exact (t.pose m).seat

private lemma chair :
    RegistersAgree b t.k 0 (x (.chair m)) (play 1 (t.pose m).c) := by
  rw [play_one]; exact (t.pose m).chair

private lemma switch :
    dist (dist (t.star F) (t.sit F m))
      (dist (F.pt (t.pose m).G t.z) (F.pt 1 (t.pose m).c)) ≤ ε := by
  let r := t.pose m
  have sub : dist (t.star F) (F.pt r.D r.c) = dist (F.pt r.G t.z) (F.pt 1 r.c) := by
    rw [star, F.sameLoc t.ok (P.arc.mul r.okD r.ok) t.admissiblePair r.loc,
      ← F.dist_mul r.okD r.ok P.arc.one t.admissiblePair r.warm, mul_one]
  rw [← sub]
  refine (dist_dist_dist_le ..).trans ?_
  rw [dist_self, zero_add, dist_comm]
  refine bound_close F r.okD P.arc.one r.warm r.admissiblePair ?_
  rw [play_one]
  exact r.turn

include slim

private lemma charge :
    dist (t.star F) (t.sit F m) ≤ rad (bill x m) + 2 * ε := by
  let r := t.pose m
  have a := sub_le_iff_le_add'.mp ((le_abs_self _).trans (t.switch F m))
  have b := upper F slim r.ok P.arc.one t.admissiblePair r.warm r.sync (t.chair m)
  refine (a.trans (add_le_add b le_rfl)).trans_eq ?_
  rw [bill, add_zero, add_assoc, two_mul]

private lemma payment :
    rad (bill x .mid) ≤ dist (t.star F) (t.sit F .mid) + 2 * ε := by
  let r := t.pose .mid
  have a := t.switch F .mid
  rw [dist_comm, Real.dist_eq] at a
  replace a := sub_le_iff_le_add'.mp ((le_abs_self _).trans a)
  have b := lower F slim (r.same rfl) P.same.one t.admissiblePair r.warm r.sync (t.chair .mid)
  refine (b.trans (add_le_add a le_rfl)).trans_eq ?_
  rw [add_zero, add_assoc, two_mul]

include t in
private lemma clear : Clear (bill x m) :=
  (t.pose m).sync.clear slim (t.pose m).chair

variable (spin_ok : Spinnable P) (e : ∀ n, X n ≃ X n)
variable (iso : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i)))
variable (fixed : (x .star).relabel (fun i => e (s.f.n i)) = x .star)
include spin_ok iso fixed F

private lemma spin_star :
    dist (t.star F) (F.pt (spin t.k e * t.A) t.z) ≤ ε + ε := by
  have ok : P.arc.ok (spin t.k e) := P.incl (spin_ok _)
  have sy := t.sync.spin_play e iso
  rw [fixed, ← play_mul] at sy
  have a := upper F slim t.ok (P.arc.mul ok t.ok) t.admissiblePair t.admissiblePair t.sync sy
  rwa [LimitState.sq_self, rad_zero, zero_add] at a

private lemma spin_bound :
    dist (t.star F) (F.pt (spin t.k e) (t.pose m).a) ≤ rad (bill x m) + 4 * ε := by
  have a := t.spin_star F slim spin_ok e iso fixed
  have ok : P.arc.ok (spin t.k e) := P.incl (spin_ok _)
  have h := F.dist_mul ok t.ok P.arc.one t.admissiblePair (t.pose m).admissiblePair
  rw [mul_one] at h
  refine ((dist_triangle ..).trans (add_le_add a
    (h.trans_le (t.charge F slim m)))).trans_eq ?_
  ring

private lemma tripod :
    Nonempty (Tripod.{1} ε
      ((x (.seat .left)).relabel (fun i => e (s.f.n i)))
      (x (.seat .right)) (x (.seat .mid))
      (bill x .left) (bill x .right) (bill x .mid)) := by
  have ok : P.same.ok (spin t.k e) := spin_ok _
  have sx := (t.pose .left).seat.spin_play e iso
  exact ⟨{
    Y := F.Y
    p := F.pt (spin t.k e) (t.pose .left).a
    q := t.sit F .right
    m := t.sit F .mid
    x := t.star F
    pq := exact_sq F slim ok P.same.one
      (t.pose .left).admissiblePair (t.pose .right).admissiblePair sx (t.seat .right)
    mp := exact_sq F slim P.same.one ok
      (t.pose .mid).admissiblePair (t.pose .left).admissiblePair (t.seat .mid) sx
    mq := exact_sq F slim P.same.one P.same.one
      (t.pose .mid).admissiblePair (t.pose .right).admissiblePair (t.seat .mid) (t.seat .right)
    p_clear := t.clear slim .left
    q_clear := t.clear slim .right
    m_clear := t.clear slim .mid
    xp := t.spin_bound F slim .left spin_ok e iso fixed
    xq := t.charge F slim .right
    xm := t.payment F slim
  }⟩

end Photo

public lemma Sharp.cn (h : Sharp X b P x)
    (slim : Slim s X) (spin_ok : Spinnable P) (germConj : DistanceComparison P b.H () θ)
    (e : ∀ n, X n ≃ X n)
    (iso : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i)))
    (fixed : (x .star).relabel (fun i => e (s.f.n i)) = x .star)
    (mid : x (.seat .mid) = ((x (.seat .left)).relabel
      (fun i => e (s.f.n i))).geo (x (.seat .right)) CAT.halfTime) :
    bill x .mid ≤ bill x .left / 2 + bill x .right / 2 -
      ((x (.seat .left)).relabel (fun i => e (s.f.n i))).sq (x (.seat .right)) / 4 := by
  refine Tripod.limit.{0,1} ?_ mid
  intro ε he
  obtain ⟨t⟩ := h ε he
  obtain ⟨F⟩ := germConj.foil t.R (b.H.sized t.admissiblePair)
  exact t.tripod F slim spin_ok e iso fixed

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
