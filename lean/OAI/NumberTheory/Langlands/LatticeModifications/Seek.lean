module
import OAI.Combinatorics.Langlands.GapSup

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.PointBill
import OAI.NumberTheory.Langlands.LatticeModifications.Sense

/-!
# Simultaneous arithmetic sensors for a campaign

Fix a year and finite list of missions, each with a point jet task.
Seek one cut passing the point tests for all missions.
Here the purely formal step: given the condition below at microscopic
limits, the yearwise optimizer always works.

Condition: for each mission and each (coarse) allowed price excess, there
is an answer of small enough price for that mission which also passes
the deep tests for *all* missions. This does not need cross-donor
calibration; we can simply intersect the answers.

The actual construction via pulse sensors must furnish this condition.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Query

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}]

structure Seek (W : WireSys B.N) (o : Outpost B)
    (l : S.Scope o.p) (y : ℕ → S.QuakeShape) (w : Sigils) where
  m : Mission W o l y
  bill : m.I → PointBill (o.bundle S w)

namespace Seek

variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

def query {W : WireSys B.N} {w : Sigils} (s : Seek W o l y w) (v : ℝ) :
    Query (B.Cuts S W w) :=
  after s.m.U.f s.m.lift fun j => (s.bill j).query v


variable {I : Type}

structure Session (S : FieldSetup F) (T : I → WireSys B.N) (w : I → Sigils) where
  o : Outpost B
  l : S.Scope o.p
  y : ℕ → S.QuakeShape
  yaw : ℝ
  price : ℝ → ℝ
  task : ∀ i, Seek (T i) o l y (w i)

namespace Session

variable {T : I → WireSys B.N} {w : I → Sigils}

variable (S T w) in
abbrev Answer := ∀ i, B.Cuts S (T i) (w i)

variable (s : Session S T w) (U : UFrame I)

abbrev run : Mission.Run T s.o s.l s.y :=
  fun i => (s.task i).m

abbrev bill (j : s.run.Log) : PointBill (s.o.bundle S (w j.1)) :=
  (s.task j.1).bill j.2

abbrev job := PointBill.job s.bill s.price
abbrev request (i : I) := (s.task i).query s.yaw

abbrev strong (x : Answer S T w) :=
  s.job.Strong (s.run.during U) s.yaw (s.run.lifted x)

abbrev small (x : Answer S T w) (η : ℝ) :=
  s.job.Small (s.run.during U) s.yaw (s.run.lifted x) η

structure Live : Prop where
  yaw : 0 < s.yaw
  works : s.run.Works U
  now : PointBill.Now (s.run.during U) s.bill s.price s.yaw
  budget : ∃ c : I → ℝ, (∀ i, 0 < c i) ∧
    ∀ᶠ j in (s.run.during U).f, c j.1 ≤ s.job.mass j ∧ c j.1 ≤ s.job.unit j


variable {s U} {x x' : Answer S T w} {η : ℝ}

namespace Live

open Combinatorics.Langlands

variable (h : s.Live U)
include h

lemma pass_iff : Pass U.f s.request x ↔ s.strong U x ∧ s.small U x 0 := by
  rw [show s.strong U x ∧ s.small U x 0 ↔ _ from h.now.pass_iff.symm]
  refine forall_congr' (fun n => Iff.symm ?_)
  exact U.eventually_bind

lemma accept (hx : s.strong U x) (hη : s.small U x η) {n} (hk : η < toll n) :
    ∀ᶠ i in U.f, s.request i n (x i) :=
  U.eventually_bind.mp (h.now.accept hx hη n hk)


variable {z z' : s.run.Actual w}

private lemma strong_like (hz : s.run.Takes U x z) (hz' : s.run.Takes U x z')
    (p : s.job.Strong (s.run.during U) s.yaw z) :
    s.job.Strong (s.run.during U) s.yaw z' := by
  apply p.like h.yaw
  obtain ⟨c,hc,b⟩ := h.budget
  intro ε he
  filter_upwards [b, h.works.gap hz hz' (fun i => mul_pos he (hc i))] with j bj p
  rw [gap_self,sub_zero] at p
  exact ((le_abs_self _).trans p.le).trans (mul_le_mul_of_nonneg_left bj.1 he.le)

lemma strong_iff (hz : s.run.Takes U x z) :
    s.strong U x ↔ s.job.Strong (s.run.during U) s.yaw z :=
  ⟨h.strong_like (h.works.takes _) hz, h.strong_like hz (h.works.takes _)⟩

lemma strong_inf (hx : s.strong U x) (hy : s.strong U x') :
    s.strong U (x ⊓ x') :=
  (h.strong_iff (h.works.inf (h.works.takes x) (h.works.takes x'))).mpr
    (hx.inf hy h.now.positive h.yaw)


private lemma small_mono_of (hz : s.run.Takes U x z) (hz' : s.run.Takes U x' z')
    (l : x ≤ x')
    (p : s.job.Small (s.run.during U) s.yaw z' η) :
    s.job.Small (s.run.during U) s.yaw z η := by
  obtain ⟨c,hc,b⟩ := h.budget
  intro ε he
  filter_upwards [b, h.works.gap hz hz' (fun i => mul_pos (half_pos he) (hc i)),
    p _ (half_pos he)] with j bj g p
  rw [gap_eq_zero.mpr (l _),sub_zero] at g
  have a := ((le_abs_self _).trans g.le).trans
    (mul_le_mul_of_nonneg_left bj.2 (half_pos he).le)
  calc
    _ ≤ rk (z' j) + gap (z j) (z' j) := sub_le_iff_le_add'.mp (sub_rk_le_gap ..)
    _ ≤ _ := (add_le_add p a).trans_eq (by ring)

lemma small_iff (hz : s.run.Takes U x z) :
    s.small U x η ↔ s.job.Small (s.run.during U) s.yaw z η :=
  ⟨h.small_mono_of hz (h.works.takes _) le_rfl,
    h.small_mono_of (h.works.takes _) hz le_rfl⟩

lemma small_mono (l : x ≤ x') : s.small U x' η → s.small U x η :=
  h.small_mono_of (h.works.takes _) (h.works.takes _) l

end Live


variable {ι : Type} [Finite ι] [Nonempty ι]

/-- Condition on a finite list of missions. -/
structure Funded (U : UFrame I) (r : ι → Session S T w) : Prop where
  live (j) : (r j).Live U
  sensor : ∀ η : ℝ, 0 < η → ∀ l, ∃ x, (∀ j, (r j).strong U x) ∧ (r l).small U x η

namespace Funded

variable {r : ι → Session S T w} (h : Funded U r)
include h

omit [Finite ι] in
private lemma many (e : 0 < η) (A : Finset ι) :
    ∃ x, (∀ j, (r j).strong U x) ∧ ∀ j ∈ A, (r j).small U x η := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,_⟩ := h.sensor _ e Classical.ofNonempty
    exact ⟨x,hx, by simp⟩
  | insert i A _ ih =>
    obtain ⟨x,hx,p⟩ := h.sensor _ e i
    obtain ⟨y,hy,q⟩ := ih
    refine ⟨x ⊓ y, fun j => (h.live j).strong_inf (hx j) (hy j), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (h.live j).small_mono inf_le_left p
    · exact (h.live j).small_mono inf_le_right (q j hj)


theorem possible :
    Possible U.f (fun i => joint fun j => (r j).request i) := by
  apply possible_joint
  intro n
  obtain ⟨η,pos,lt⟩ := exists_between (toll_pos n)
  let := Fintype.ofFinite ι
  obtain ⟨x,hx,p⟩ := h.many pos Finset.univ
  exact ⟨x, fun j _ k => (h.live j).accept (hx j) (p j (Finset.mem_univ _))
    (lt.trans_le (toll_anti k.le))⟩

/-- The selected answer is fully compliant. Use with a local step number,
e.g. maximum zoom of the sigils. -/
theorem compliant {k : I → ℕ} (hk : Tendsto k U.f atTop) (l : ι) :
    let x : Answer S T w := fun i => pick (joint fun j => (r j).request i) (k i)
    (r l).strong U x ∧ (r l).small U x 0 :=
  (h.live l).pass_iff.mp ((h.possible.pass hk).joint l)

end Funded
end Session
end Seek
end OAI.NumberTheory.Langlands.LatticeModifications

