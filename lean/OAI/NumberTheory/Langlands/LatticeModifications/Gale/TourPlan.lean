module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourRide

/-!
# Scheduling notation

A plan for through travel of a pair of ribbons is simply three lists
of hops: each a canopy edge labeled with a rate and lane.
Here also the notation for the scheduled output: each note a hop
decorated with timing bands (spacing) and budget.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Real
variable {p : Nat.Primes} {n : ℕ} {E D : Type} {W : World} {X : Sheet p}
  {b r : ℝ}
variable {L : Type} {Q t : ℝ}

structure Hop (p : Nat.Primes) (n : ℕ) (E L : Type) where
  post : Post p n E
  lane : L
  rate : ℝ

namespace Hop
variable (x : Hop p n E L)

def volt := x.post.volt

structure Good (b : ℝ) : Prop where
  rate : 0 ≤ x.rate
  post : x.post.Good (b * x.rate)

structure Key (y : Hop p n E L) : Prop where
  rate : x.rate = y.rate
  step : x.post.step = y.post.step

structure Link (r : ℝ) (x y : Hop p n E L) : Prop where
  rate : x.rate = y.rate
  lane : x.lane = y.lane
  post : Post.Link (r * x.rate) x.post y.post

structure Lit (X : Sheet p) (x : X.Pt → Hop p n E L) : Prop where
  rate (z w) : (x z).rate = (x w).rate
  lane (z w) : (x z).lane = (x w).lane
  post : Post.Lit X fun z => (x z).post

structure Pack (v : List (Hop p n E L)) (b R : ℝ) : Prop where
  good : ∀ x ∈ v, x.Good b
  rate : tally v Hop.rate ≤ R

lemma Good.mono {x : Hop p n E L} (h : x.Good b) (le : b ≤ r) :
    x.Good r :=
  ⟨h.rate, h.post.mono (mul_le_mul_of_nonneg_right le h.rate)⟩
end Hop

abbrev World.U (W : World) := W.B * W.H

structure Fuel where
  k : ℕ
  core : ℝ
  slow : ℝ

structure Fuel.Ok (F : Fuel) : Prop where
  core : 0 ≤ F.core
  slow : 0 ≤ F.slow

def stretch (Q b R : ℝ) := 2 * (Q * (b * R))

/-- Reserve for two slow lists using budget b. -/
def Fuel.reserve (F : Fuel) (Q b : ℝ) := 2 * stretch Q b F.slow

def Fuel.gear (F : Fuel) (W : World) (Q : ℝ) : Gear where
  k := F.k
  h := F.reserve Q W.U + stretch Q W.U F.core
  l := F.reserve Q W.U

structure Plan (p : Nat.Primes) (n : ℕ) (E L : Type) where
  core : List (Hop p n E L)
  spur : List (Hop p n E L)
  app : List (Hop p n E L)
  cost : ℝ

namespace Plan

variable (x : Plan p n E L)

def hops := x.core ++ x.spur ++ x.app

def score := tally x.core Hop.volt

structure Legal (W : World) (F : Fuel) : Prop where
  count : x.hops.length + x.hops.length ≤ F.k
  core : Hop.Pack x.core W.U F.core
  spur : Hop.Pack x.spur W.P F.slow
  app : Hop.Pack x.app x.cost F.slow
  cost : x.cost ∈ Set.Icc 0 W.P

structure Bare : Prop where
  core : ∀ a ∈ x.core, a.volt = 0
  spur : x.spur = []
  app : x.app = []

def Key (y : Plan p n E L) := List.Forall₂ Hop.Key x.core y.core

structure Link (W : World) (r : ℝ) (x y : Plan p n E L) : Prop where
  core : List.Forall₂ (Hop.Link r) x.core y.core
  spur : (r = W.P ∧ x.spur = []) ∨ List.Forall₂ (Hop.Link r) x.spur y.spur
  app : x.app = []
  cost : y.cost ≤ r

structure Lit (X : Sheet p) (x : X.Pt → Plan p n E L) : Prop where
  core : Tape (Hop.Lit X) fun z => (x z).core
  spur : Tape (Hop.Lit X) fun z => (x z).spur
  app : Tape (Hop.Lit X) fun z => (x z).app
  cost (z w) : (x z).cost = (x w).cost

end Plan

structure Note (p : Nat.Primes) (n : ℕ) (E L : Type) where
  hop : Hop p n E L
  fast : Bool
  center : ℝ
  budget : ℝ

namespace Note
variable (x : Note p n E L)

def cap (Q : ℝ) := Q * x.budget
def lo (Q : ℝ) := x.center - x.cap Q
def hi (Q : ℝ) := x.center + x.cap Q

structure Good : Prop where
  budget : 0 ≤ x.budget
  post : x.hop.post.Good x.budget

structure Air (Q h l : ℝ) : Prop where
  good : x.Good
  lower : 0 ≤ x.lo Q
  upper : x.hi Q ≤ h
  slow : x.fast = false → x.hi Q ≤ l

def split (Q : ℝ) (x y : Note p n E L) := y.hi Q ≤ x.lo Q

def Small (A Q : ℝ) := x.fast = false ∧ x.hi Q ≤ A

def Bare := x.fast ∧ x.hop.volt = 0

def base (k : Step n E → ℝ) (x : Note p n E L) :=
  if x.fast then k x.hop.post.step * (-x.center) else 0

def score := if x.fast then x.hop.volt else 0

structure Link (Q l t : ℝ) (x y : Note p n E L) : Prop where
  fast : x.fast = y.fast
  lane : x.hop.lane = y.hop.lane
  center : x.center = y.center
  budget : x.budget = y.budget
  near : ∃ a ≥ 0,
    (x.fast → Q * a ≤ t * x.cap Q) ∧
    (x.fast = false → Q * a ≤ x.cap Q ∧ Q * a ≤ t * l) ∧
    Post.Link a x.hop.post y.hop.post

structure Lit (X : Sheet p) (x : X.Pt → Note p n E L) : Prop where
  hop : Hop.Lit X fun z => (x z).hop
  center (z w) : (x z).center = (x w).center
  budget (z w) : (x z).budget = (x w).budget

structure Valid (Q : ℝ) (g : Gear) (v : List (Note p n E L)) : Prop where
  count : v.length + v.length ≤ g.k
  air : ∀ x ∈ v, x.Air Q g.h g.l
  apart : v.Pairwise (split Q)

def Match (Q l t : ℝ) (u v : List (Note p n E L)) :=
  ∃ v' w, v = v' ++ w ∧ List.Forall₂ (Link Q l t) u v' ∧ ∀ x ∈ w, x.Small (t * l) Q

end Note

namespace Tape
variable {α β : Type} {P : (D → α) → Prop} {K : (D → β) → Prop}
  {l k : D → List α}

lemma append (h : Tape P l) (h' : Tape P k) : Tape P fun z => l z ++ k z := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨w, hw, h'⟩ := h'
  exact ⟨v++w, by simp [hv, hw], fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)⟩

@[elab_as_elim]
lemma induct {motive : (D → List α) → Prop} (nil : motive fun _ => [])
    (cons : ∀ x l, P x → Tape P l → motive l → motive fun z => x z :: l z)
    (h : Tape P l) : motive l := by
  obtain ⟨v, hv, h⟩ := h
  rw [funext hv]
  clear hv
  induction v with
  | nil => exact nil
  | cons x v ih =>
    obtain ⟨hx, h⟩ := List.forall_mem_cons.mp h
    exact cons x _ hx ⟨_, fun _ => rfl, h⟩ (ih h)

lemma map (h : Tape P l) (f : D → α → β) (hf : ∀ x, P x → K (fun z => f z (x z))) :
    Tape K fun z => (l z).map (f z) := by
  refine induct ?_ ?_ h
  · exact .nil
  · exact fun _ _ hx _ ih => .cons (hf _ hx) ih

lemma pair (h : Tape P l) (R : α → α → Prop) (z w : D)
    (hr : ∀ x, P x → R (x z) (x w)) : List.Forall₂ R (l z) (l w) := by
  refine induct ?_ ?_ h
  · exact .nil
  · exact fun _ _ hx _ ih => .cons (hr _ hx) ih

end Tape

namespace tally
variable {α : Type} {v : List α} {f : α → ℝ}

lemma nonneg (h : ∀ x ∈ v, 0 ≤ f x) : 0 ≤ tally v f :=
  List.sum_nonneg (by simpa)

lemma single_le (h : ∀ x ∈ v, 0 ≤ f x) {x} (hx : x ∈ v) : f x ≤ tally v f :=
  List.single_le_sum (by simpa) _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

end tally

namespace stretch
variable {R R' : ℝ} (hq : 0 ≤ Q)
include hq

lemma nonneg (hb : 0 ≤ b) (hr : 0 ≤ R) : 0 ≤ stretch Q b R := by
  unfold stretch; positivity

lemma mono (hb : 0 ≤ b) (hr : R ≤ R') : stretch Q b R ≤ stretch Q b R' := by
  unfold stretch; gcongr

lemma budget (le : b ≤ r) (hr : 0 ≤ R) : stretch Q b R ≤ stretch Q r R := by
  unfold stretch; gcongr

end stretch

namespace Fuel.Ok
variable {F : Fuel} (h : F.Ok) (hw : W.Ok) (hq : 0 ≤ Q)
include h hq

lemma reserve_nonneg (hb : 0 ≤ b) : 0 ≤ F.reserve Q b :=
  mul_nonneg (by norm_num) (stretch.nonneg hq hb h.slow)

lemma mono (le : b ≤ r) : F.reserve Q b ≤ F.reserve Q r :=
  mul_le_mul_of_nonneg_left (stretch.budget hq le h.slow) (by norm_num)

lemma half (hb : 0 ≤ b) : stretch Q b F.slow ≤ F.reserve Q b := by
  rw [Fuel.reserve, two_mul]
  exact le_add_of_nonneg_right (stretch.nonneg hq hb h.slow)

include hw

lemma le_gear : (F.gear W Q).l ≤ (F.gear W Q).h :=
  le_add_of_nonneg_right (stretch.nonneg hq hw.budget.le h.core)

end Fuel.Ok

lemma World.Ok.t_reserve (hw : W.Ok) (F : Fuel) (Q r : ℝ) :
    W.t r * (F.gear W Q).l = F.reserve Q r := by
  change _ * F.reserve _ (W.B * W.H) = _
  unfold Fuel.reserve stretch
  linear_combination 4 * Q * F.slow * hw.t_eq r

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
