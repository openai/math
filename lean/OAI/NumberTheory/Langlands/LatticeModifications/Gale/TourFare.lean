module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourChord

/-!
# Fare comparison at one slit point

The contribution to moment is the sum over the hot half. Its deviation from
base is bounded via disjointness of fast bands. Under a link, its change,
up to a tiny error, is just that of the sum of prices of fast bells.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def tally {α : Type} (s : List α) (f : α → ℝ) := (s.map f).sum

namespace tally

variable {α β : Type} (x : α) (s t : List α) (f g : α → ℝ)

@[simp] lemma nil : tally [] f = 0 := rfl
@[simp] lemma cons : tally (x :: s) f = f x + tally s f := by simp [tally]
@[simp] lemma append : tally (s ++ t) f = tally s f + tally t f := by simp [tally]
lemma map (h : α → β) (k : β → ℝ) : tally (s.map h) k = tally s (fun x => k (h x)) := by
  rw [tally, List.map_map]
  rfl

lemma const (c : ℝ) : tally s (fun _ => c) = s.length * c := by
  induction s <;> simp [*, add_mul, add_comm]

lemma add : tally s (fun x => f x + g x) = tally s f + tally s g := List.sum_map_add

lemma sub : tally s (fun x => f x - g x) = tally s f - tally s g := by
  induction s <;> simp [*]
  ring

lemma mul (a : ℝ) : tally s (fun x => a * f x) = a * tally s f := List.sum_map_mul_left ..

variable {s t f g}

lemma congr (h : ∀ x ∈ s, f x = g x) : tally s f = tally s g :=
  congrArg List.sum (List.map_congr_left h)

lemma bound (h : ∀ x ∈ s, |f x| ≤ g x) : |tally s f| ≤ tally s g := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.mp h
    rw [cons, cons]
    exact (abs_add_le _ _).trans (add_le_add a (ih b))

variable {u : List β} {k : β → ℝ} {R : α → β → Prop}

lemma eq (h : List.Forall₂ R s u) (e : ∀ x y, R x y → f x = k y) :
    tally s f = tally u k := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [cons, cons, ih, e _ _ h]

lemma diff (h : List.Forall₂ R s u) (C : ℝ) (e : ∀ x y, R x y → |k y - f x| ≤ C) :
    |tally u k - tally s f| ≤ u.length * C := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [cons, cons, add_sub_add_comm, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le ..).trans ((add_le_add (e _ _ h) ih).trans (add_comm _ _).le)

end tally

namespace Bell

open Pass

variable (x : Bell p ι)

def tick (b : Bool) (d : Pitch p ι) := ∑ i ∈ (x.ear b).cell.pick, d (b, x) i
def bare (b : Bool) := (x.ear b).cell.pick.card * x.bias b
def base := if x.fast then x.bare true else 0
def score := if x.fast then (x.ear true).price else 0

lemma tick_live (b) : x.tick b live = x.bare b + (x.ear b).price := by
  simp [tick, live, bare, Finset.sum_add_distrib, (x.ear b).sum_q]

lemma tick_bound {b d} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |d (b, x) i| ≤ C) :
    |x.tick b d| ≤ Fintype.card ι * C := by
  let s := (x.ear b).cell.pick
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := s) fun i _ => h i).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hC

variable {x} {y : Bell p ι} {l t : ℝ}

lemma Link.bare_eq (g : Link l t x y) (b) : x.bare b = y.bare b := by
  obtain ⟨_, _, _, _, n⟩ := g.near
  simp [bare, bias, (n b).pick, g.center_eq]

lemma Link.base_eq (g : Link l t x y) : x.base = y.base := by
  simp [base, g.fast_eq, g.bare_eq]

def net (x : Bell p ι) := x.tick true live - x.score

lemma Link.fare (g : Link l t x y) (hn : 0 ≤ t * l) :
    |y.net - x.net| ≤ Fintype.card ι * (t * l) := by
  rw [net, net, tick_live, tick_live, g.bare_eq]
  cases f : x.fast
  · simp only [score, g.fast_eq, f, Bool.false_eq_true, ↓reduceIte, sub_zero, add_sub_add_left_eq_sub]
    obtain ⟨a, ha, _, bounds, n⟩ := g.near
    refine ((n true).price_le ha).trans ?_
    have le : a ≤ t * l := by
      have : 1 ≤ factor ι := by unfold factor; linarith
      exact (le_mul_of_one_le_left ha this).trans (bounds f).2
    gcongr
  · simpa [score, g.fast_eq, f] using mul_nonneg (Nat.cast_nonneg' (Fintype.card ι)) hn

lemma Small.fare (sm : x.Small l t) {h} (ha : x.Air h l) (hn : 0 ≤ t * l) :
    |x.net| ≤ Fintype.card ι * (t * l) := by
  simp [net, score, sm.1]
  refine tick_bound _ hn fun i => (abs_add_le ..).trans (le_trans ?_ sm.2)
  rw [show x.bias true = -x.center from rfl, abs_neg, abs_of_nonneg (ha.cap.trans ha.lower)]
  gcongr
  exact (ha.q true i).trans (half_le_self ha.cap)

end Bell

namespace Pass

variable (r : Pass p ι)

def base := tally r.bells Bell.base
def score := tally r.bells Bell.score
def sound (b : Bool) (d : Pitch p ι) := tally r.bells fun x => x.tick b d

lemma net : r.sound true live - r.score = tally r.bells Bell.net :=
  (tally.sub ..).symm

lemma head_sum (d) : r.clasp.head.sum cell d = r.sound true d := by
  simp only [clasp, Clasp.head, Ribbon.sum, List.map_map, List.map_reverse, List.sum_reverse]
  rfl

lemma tail_sum (d) : r.clasp.tail.sum cell d = r.sound false d := by
  simp only [clasp, Clasp.tail, Ribbon.sum, List.map_map]
  rfl

lemma wipe_base : r.wipe.base = r.base := by
  rw [base, wipe_bells, tally.map]
  rfl

lemma wipe_sound (b) : r.wipe.sound b live = r.sound b live := by
  rw [sound, wipe_bells, tally.map, sound]
  refine tally.congr fun x _ => ?_
  rw [Bell.tick_live, Bell.tick_live]
  rfl

/-- Pass with zero prices for hot cells and only fast steps. -/
def Plain := ∀ x ∈ r.bells, x.fast ∧ (x.ear true).price = 0

variable {r} {s : Pass p ι} {k : ℕ} {h l t : ℝ}

lemma Plain.sound (g : r.Plain) : r.sound true live = r.base := by
  refine tally.congr fun x hx => ?_
  rw [Bell.tick_live, (g x hx).2, add_zero, Bell.base, ite_eq_left (g x hx).1]

lemma Plain.score (g : r.Plain) : r.score = 0 := by
  have : r.score = tally r.bells (fun _ => 0) :=
    tally.congr fun x hx => by simp [Bell.score, (g x hx).2]
  rw [this, tally.const, mul_zero]

lemma Link.base_eq (g : Link l t r s) : r.base = s.base := by
  obtain ⟨v, w, e, j, c⟩ := g
  have : tally w Bell.base = tally w (fun _ => 0) :=
    tally.congr fun x hx => by simp [Bell.base, (c x hx).1]
  rw [base, base, e, tally.append, this, tally.const, mul_zero, add_zero]
  exact tally.eq j fun _ _ h => h.base_eq

lemma Valid.length (hv : r.Valid k h l) : (r.bells.length : ℝ) ≤ k := by
  exact_mod_cast (Nat.le_add_right ..).trans hv.count

lemma Link.fare (g : Link l t r s) (hv : s.Valid k h l) (hn : 0 ≤ t * l) :
    |(s.sound true live - s.score) - (r.sound true live - r.score)| ≤
      k * (Fintype.card ι * (t * l)) := by
  obtain ⟨v, w, e, j, c⟩ := g
  apply le_trans _ (mul_le_mul_of_nonneg_right hv.length (mul_nonneg (by positivity) hn))
  rw [net, net, e, tally.append, List.length_append, Nat.cast_add, add_mul, add_sub_right_comm]
  apply (abs_add_le ..).trans
  refine add_le_add (tally.diff j _ fun _ _ h => h.fare hn) ?_
  rw [← tally.const]
  exact tally.bound fun x hx => (c x hx).fare (hv.air x (by simp [e, hx])) hn

lemma Valid.cap (hv : r.Valid k h l) (hn : 0 ≤ h) : tally r.bells Bell.cap ≤ h := by
  suffices ∀ v : List (Bell p ι), (∀ x ∈ v, x.Air h l) → v.Pairwise Bell.split →
      ∀ L ≥ 0, (∀ x ∈ v, x.center + x.cap ≤ L) → tally v Bell.cap ≤ L from
    this _ hv.air hv.apart h hn fun x hx => (hv.air x hx).upper
  intro v
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.forall_mem_cons, List.pairwise_cons, tally.cons]
    rintro ⟨a, b⟩ ⟨c, d⟩ L _ high
    have f := ih b d _ (sub_nonneg.mpr a.lower) c
    linarith only [f, a.cap, high x List.mem_cons_self]

lemma Plays.deviation {m d} (hp : r.Plays m d) (hv : r.Valid k h l) (hn : 0 ≤ h)
    (hl : 0 ≤ l) : |r.sound true d - r.base| ≤ Fintype.card ι * (h + k * l) := by
  rw [sound, base, ← tally.sub]
  have step (x) (hx : x ∈ r.bells) :
      |x.tick true d - x.base| ≤ Fintype.card ι * (x.cap + l) := by
    have ha := hv.air x hx
    have HC := add_nonneg ha.cap hl
    cases f : x.fast
    · simp [Bell.base, f]
      apply Bell.tick_bound _ HC
      intro i
      cases c : m x
      · have H : |d (true, x) i - (-x.center)| ≤ x.cap := hp.band x hx c true i
        rw [abs_le] at H ⊢
        constructor <;> linarith only [H, ha.slow f, ha.cap, ha.lower]
      · rwa [(hp.cut x hx c).2, abs_zero]
    · have H : x.tick true d - x.base =
          x.tick true (fun a i => d a i - x.bias true) := by
        simp [Bell.tick, Bell.base, f, Finset.sum_sub_distrib, Bell.bare]
      have c : m x = false := Bool.eq_false_iff.mpr fun c => by simpa [f] using (hp.cut x hx c).1
      rw [H]
      exact Bell.tick_bound _ HC fun i => (hp.band x hx c true i).trans (le_add_of_nonneg_right hl)
  apply (tally.bound step).trans
  rw [tally.mul, tally.add, tally.const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hv.cap hn) (mul_le_mul_of_nonneg_right hv.length hl)) (by positivity)

end Pass

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
