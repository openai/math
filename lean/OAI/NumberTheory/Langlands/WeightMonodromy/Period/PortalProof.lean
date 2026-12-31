module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PeriodStreak
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Project.Projector
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.MasterBounds

/-!
# Assembling portals

Three independent pieces go in: motions (arenas), period evaluation
(projectors) and Hermite interpolation (streaks).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Project

variable {r : Run}

local notation "Ct" => Tilt r.P.p (Cp r.P.p)

/-- We choose arenas (at a given target phase) with common center data. -/
structure Race (r : Run) where
  play (q : Jump r) (i : ℕ) : Arena r.P

variable {z : Tilt r.P.p (Cp r.P.p)} {K : ℕ}

def glint (a : Arena r.P) (x : a.d.T.X) : Glint r := ⟨a.d.y x, a.d.int x⟩

namespace Race

open ArithmeticGeometry.Langlands

variable (t : Race r)

def center (q : Jump r) : Family r :=
  fun i => glint (t.play q i) (t.play q i).tr.c

def aim (q : Jump r) : r.Sail := fun i => (t.play q i).center

structure Valid (z : Ct) (K : ℕ) : Prop where
  play (q i) :
    (t.play q i).Valid z K (r.dial i).depth (q.j i) (q.k i) (q.count i)
  large (i) : r.t i ^ 200 ≤ (r.dial i).depth
  same {q q' : Jump r} (he : q.phase = q'.phase) :
    t.center q = t.center q' ∧ t.aim q = t.aim q'

set_option exponentiation.threshold 1000 in
lemma exists_race (hz : Beacon r.P z K) (ht : ∀ i, K + 2 ≤ r.t i) :
    ∃ t : Race r, t.Valid z K := by
  have hone (i) : 1 < r.t i := (by omega : 1 < K + 2).trans_le (ht i)
  have large (i) : r.t i ^ 200 ≤ (r.dial i).depth :=
    (Nat.pow_le_pow_right (r.t_pos i) (show 200 ≤ 1000 by decide)).trans
      (r.depth_bounds (hone i)).1
  have big (i) : K < (r.dial i).depth :=
    (by omega : K < K + 2).trans_le (((ht i).trans (Nat.le_self_pow (by decide) _)).trans
      (large i))
  choose y g h using fun i k => hz.arena _ k (big i)
  have ratio (q : Jump r) (i) :
      r.P.ram * ((r.dial i).depth + 1) * r.P.Q ^ (q.k i - q.j i) < q.count i :=
    Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (r.depth_bounds (hone i)).2 r.P.ram_pos)
      (pow_pos (r.dial_positive i).Q_pos _)
  choose a valid center aim using fun (q : Jump r) i =>
    h i _ _ _ (q.le i) (ratio q i)
  refine ⟨⟨a⟩, valid, large, fun {q q'} he => ⟨?_, ?_⟩⟩
  · exact funext fun i => Glint.ext ((center q i).trans (by rw [he]; exact (center q' i).symm))
  · exact funext fun i => (aim q i).trans (by rw [he]; exact (aim q' i).symm)

abbrev Threads (q : Jump r) := ∀ i, (t.play q i).tr.U

def sail {q} (x : t.Threads q) : r.Sail :=
  fun i => (t.play q i).terminal (x i)

def terminal {q} (x : t.Threads q) : Family r :=
  fun i => glint _ (x i).val

variable {t}

lemma Valid.center (h : t.Valid z K) (q : Jump r) :
    Models (t.center q) q.k (t.aim q) := by
  have good (i) := (t.play q i).tr.match_c
  have good' (i) := h.play q i
  simp_rw [fun i => (good' i).dc, fun i => (good' i).gc, fun i => (good' i).contact] at good
  exact ⟨fun i => (good' i).degree_c, fun i => (good i).norm, fun i => (good i).close⟩

lemma Valid.terminal (h : t.Valid z K) {q} (x : t.Threads q) :
    Models (t.terminal x) q.j (t.sail x) := by
  have good (i) := (t.play q i).tr.match_t (x i)
  have good' (i) := h.play q i
  simp_rw [fun i => (good' i).dt, fun i => (good' i).gt, fun i => (good' i).contact] at good
  exact ⟨fun i => (good' i).degree_t _, fun i => (good i).norm, fun i => (good i).close⟩

lemma Admits.still_first (r : Run) : Admits (still r) .first := by
  refine ⟨fun _ => 0, fun i => ⟨fun a => ?_, ?_, ?_⟩⟩
  · rw [Glint.twist_apply, mul_zero, pow_zero, pow_one]; rfl
  · rw [pow_zero]; exact le_rfl
  · rw [pow_zero, mul_one]; exact (r.dial_positive i).cap_pos

lemma bound {d : Dial} (h : d.Positive) (phase : Phase) :
    d.Q ^ d.targetShift phase ≤ d.win phase.narrow ∧
      d.win phase.narrow ≤ d.cap * d.Q ^ d.targetShift phase := by
  refine ⟨?_, h.win_le _ _ (by cases phase <;> simp [Phase.narrow, Dial.targetShift])⟩
  rw [d.win_narrow, Dial.target, Dial.charge]
  exact le_trans (le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos d.Z_pos h.Ns_pos))
    (Nat.le_mul_of_pos_left _ h.win_pos)) (Nat.le_mul_of_pos_right _ d.Z_pos)

lemma Valid.admits (h : t.Valid z K) (q : Jump r) :
    Admits (t.center q) q.phase.narrow :=
  ⟨q.k, fun i => ⟨(h.center q).clear i, bound (r.dial_positive i) _⟩⟩

abbrev Ink (r : Run) := ∀ b, r.C.Tags → ℕ → Glint r → Sq r b

variable (t)

def portal (q : Jump r) (I : Ink r) : Portal r where
  d i := (t.play q i).d
  tr i := (t.play q i).tr
  st i := (t.play q i).terminal
  aim := t.aim q
  color b k i x := I b k i (glint _ x)

variable {t}

lemma Valid.portal (h : t.Valid z K) {I : Ink r} (hi : ∀ b k i, MakesAnalytic (I b k i))
    (q : Jump r) : (t.portal q I).Valid q where
  analytic b k i := hi b k i _ (glint _) (h.play q i).analytic
  dt i := (h.play q i).dt
  dc i := (h.play q i).dc
  gt i := (h.play q i).gt
  gc i := (h.play q i).gc
  denom i := (h.play q i).denom
  contact i := le_trans (by exact_mod_cast h.large i) (h.play q i).contact.ge

lemma Valid.aligns (h : t.Valid z K) (hz : Beacon r.P z K) (I : Ink r) :
    (t.portal (.herm r) I).Aligns z := by
  refine ⟨fun i => (h.play (.herm r) i).analytic, hz.depth, hz.fixed, fun i a => ?_,
    K, fun i x l hl => ?_⟩
  · have hc := (h.center (.herm r)).clear i a
    rw [Glint.twist_apply, show (Jump.herm r).k i = 1 from rfl, mul_one, ← r.P.q_eq] at hc
    exact hc
  · have hx := (h.play (.herm r) i).tilt x hl
    rw [show (Jump.herm r).j i = 0 from rfl, mul_zero, Adic.Drift.twist_zero] at hx
    exact hx

variable (p : Projector r)

def herm : Ink r
  | false => p.m.color
  | true => fun k i => if k = 0 then (p.p true).band i 0 else fun _ => 0

lemma herm_zero (t : Race r) (x : (t.portal (.herm r) (herm p)).Path)
    (k : r.C.Tags) (hk : k ≠ 0) :
    (t.portal (.herm r) (herm p)).palette x true k = 0 := by
  ext a b i
  change herm p true k i _ a b = _
  simp only [herm, ite_eq_right hk]
  rfl

def finish (l : r.C.Tags) : Ink r :=
  fun b _ i => (p.p b).band i (r.shift i l)

variable (t)

/-- Combine the two phases. -/
def portals (s : Streak (t.portal (.herm r) (herm p))) : Portals r where
  h := t.portal (.herm r) (herm p)
  streak := s
  f k := t.portal (.finish r k) (finish p k)
  aim := t.aim (.finish r 0)
  U b := (p.p b).U (still r)
  V b := (p.p b).U (t.center (.finish r 0))
  W := p.m.W (t.center (.herm r))

variable {t p}

lemma portals_valid (ht : t.Valid z K) (hp : p.Valid z)
    {s : Streak (t.portal (.herm r) (herm p))} (hs : s.Valid)
    (ha : ∀ i x, Aligns r z ((t.play (.herm r) i).terminal x) (s.u i x) (r.n i)) :
    (t.portals p s).Valid := by
  have ink : ∀ b k i, MakesAnalytic (herm p b k i) := by
    rintro (_|_) k i
    · exact hp.multi.analytic k i
    · simp only [herm]; split
      · exact (hp.single true).analytic _ _
      · intro _ _ _ _ a b; exact .const _
  have same (k : r.C.Tags) := ht.same (q := .finish r k) (q' := .finish r 0) rfl
  refine ⟨ht.portal ink _, hs, fun k => ht.portal (I := finish p k)
    (fun b _ _ => (hp.single b).analytic _ _) _, fun k => (same k).2, ?_⟩
  let h := Jump.herm r
  let f := Jump.finish r
  refine {
    h_degree x := (ht.terminal (q := h) x).sails
    h_degree' := (ht.center h).sails
    f_degree k x := (ht.terminal (q := f k) x).sails
    f_degree' := (ht.center (f 0)).sails
    unit_U b := (hp.single b).unit (Admits.still_first r)
    unit_V b := (hp.single b).unit (ht.admits (f 0))
    unit_W := hp.multi.unit (ht.admits h)
    h_first x := hp.multi.source .first (ht.terminal (q := h) x) (s.seq x)
      (fun i => ha i (x i))
    h_high x k := hp.multi.high k (t.terminal (q := h) x)
    h_second x := (hp.single true).source .first (ht.terminal (q := h) x)
    h_zero x := herm_zero p t ((t.portal h (herm p)).point x)
    h_zero' := herm_zero p t ((t.portal h (herm p)).c)
    h_one := hp.multi.one (t.center h)
    f_source k x b := (hp.single b).source .second (ht.terminal (q := f k) x)
    f_target k b := ?_
  }
  change r.EqAt _ _ (_ * (p.p b).U (t.center (Jump.finish r 0)))
  rw [← (same k).1]
  exact (hp.single b).target (f k).j (ht.admits (f k))

end Race
end Project

public theorem portalsAPI {ady : Spread → Prop}
    (arenas : ArenaAPI) (streaks : StreakAPI)
    (proj : ∀ r : Run, ady r.P → Project.Projects r) : PortalsAPI ady := by
  intro c hady
  obtain ⟨z, K, hz⟩ := arenas c.P
  refine ⟨K + 2, fun w hw => ?_⟩
  let r : Run := ⟨w, c⟩
  obtain ⟨t, ht⟩ := Project.Race.exists_race (r := r) hz hw
  obtain ⟨p, hp⟩ := proj r hady z hz.depth hz.fixed
  obtain ⟨s, hs, ha⟩ := streaks _ _ (ht.aligns hz (Project.Race.herm p))
  exact ⟨t.portals p s, Project.Race.portals_valid ht hp hs ha⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
