module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourRow
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourInk
import OAI.NumberTheory.Langlands.LatticeModifications.Clean
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Pointwise canopy edges

A Post is a Stroke at one point. Tails are two successive lists
of such edges to append to the main path. The lists carry different
pole budgets; the second is used for terminal extensions in an accent
while the first is part of the canonical canopy.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Real
variable {p : Nat.Primes} {n : ℕ} {E D : Type} {W : World} {X : Sheet p}
  {b r : ℝ}

abbrev Plinth (p : Nat.Primes) (n : ℕ) (E : Type) :=
  Gauge n E (Frame p (K p))

def Gleam (X : Sheet p) (x : X.Pt → Lat p n E) :=
  ∃ f : X.Pt → Plinth p n E,
    X.Analytic (fun z => Gauge.map MF.of (f z)) ∧ ∀ z, Coset.mk _ (f z) = x z

structure Post (p : Nat.Primes) (n : ℕ) (E : Type) where
  step : Step n E
  tag : StringTag p
  src : Lat p n E
  dst : Lat p n E
  mer : Mer p n E

namespace Post
variable (x : Post p n E)

structure Good (b : ℝ) : Prop where
  modifies : x.step.Modifies x.tag.z x.src x.dst
  renders : x.step.Renders x.tag x.mer x.src x.dst
  clean : x.mer.Clean b

def volt := x.step.voltage x.tag x.mer

structure Link (r : ℝ) (x y : Post p n E) : Prop where
  step : x.step = y.step
  tag : x.tag = y.tag
  src : x.src = y.src
  dst : x.dst = y.dst
  twin : x.step.Twin x.tag x.mer y.mer r

structure Lit (X : Sheet p) (x : X.Pt → Post p n E) : Prop where
  step (z w) : (x z).step = (x w).step
  tag (z w) : (x z).tag = (x w).tag
  mer : X.Analytic fun z => (x z).mer

def Trail : Lat p n E → List (Post p n E) → Lat p n E → Prop
  | u, [], v => u = v
  | u, x :: l, v => u = x.src ∧ Trail x.dst l v

lemma Trail.nil (u : Lat p n E) : Trail u [] u := by rw [Trail]

lemma Trail.append {u v w : Lat p n E} {l k} (h : Trail u l v) (h' : Trail v k w) :
    Trail u (l ++ k) w := by
  induction l generalizing u with
  | nil =>
    rw [Trail] at h
    simpa [h]
  | cons x l ih =>
    rw [Trail] at h
    rw [List.cons_append, Trail]
    exact ⟨h.1, ih h.2⟩

variable {x}

lemma Good.mono (h : x.Good b) {b'} (le : b ≤ b') : x.Good b' :=
  ⟨h.modifies, h.renders, ⟨h.clean.balanced, h.clean.pole.mono le⟩⟩

lemma Good.zero (h : x.Good 0) : x.volt = 0 :=
  Step.voltage_zero _ _ h.clean.pole

lemma Link.delta {y} (h : Link r x y) (hr : 0 ≤ r) :
    |y.volt - x.volt| ≤ n * r := by
  unfold volt
  rw [← h.step, ← h.tag]
  exact h.twin.voltage_le hr

lemma exists_good_zero {s : Step n E} {t : StringTag p} {u v : Lat p n E}
    (h : s.Modifies t.z u v) :
    ∃ f, Good ⟨s, t, u, v, f⟩ 0 := by
  obtain ⟨x, hx, hy⟩ := h
  subst u v
  exact ⟨_, ⟨x, rfl, rfl⟩, Step.renders_of _ _ x, (Gauge.pole_mf_of x).clean⟩

lemma Good.link {s : Step n E} {t : StringTag p} {u v : Lat p n E} {f g}
    (h : Good ⟨s, t, u, v, f⟩ 0) (h' : Good ⟨s, t, u, v, g⟩ b) :
    Link b ⟨s, t, u, v, f⟩ ⟨s, t, u, v, g⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simpa using h.renders.twin h'.renders h.clean.pole h'.clean.pole

lemma Trail.swap {l k : List (Post p n E)} (h : List.Forall₂ (Link r) l k)
    {u v} (h' : Trail u l v) : Trail u k v := by
  induction h generalizing u with
  | nil => exact h'
  | cons h _ ih =>
    rw [Trail] at h'
    rw [Trail, ← h.src, ← h.dst]
    exact ⟨h'.1, ih h'.2⟩

end Post

def Stroke.post (a : Stroke p n E D) (d : D) : Post p n E :=
  ⟨a.step, a.tag, a.src d, a.dst d, a.mer d⟩

lemma Stroke.Good.post {a : Stroke p n E D} (h : a.Good b) (d : D) :
    (a.post d).Good b := ⟨h.modifies d, h.renders d, h.clean d⟩

lemma Stroke.Trace.post {a : Stroke p n E D} (ha : a.Good b)
    {f ξ} (h : a.Trace X b r f ξ) :
    ∃ g : X.Pt → Mer p n E,
      let x z := {a.post (f z) with mer := g z}
      Post.Lit X x ∧
      ∀ z, (x z).Good b ∧ Post.Link r (a.post (f z)) (x z) ∧
        (x z).volt - (a.post (f z)).volt = ξ z := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, ⟨fun _ _ => rfl, fun _ _ => rfl, hg⟩, fun z => ?_⟩
  obtain ⟨hc, hr, ht, hv⟩ := h z
  exact ⟨⟨ha.modifies _, hr, hc⟩, ⟨rfl, rfl, rfl, rfl, ht⟩, sub_eq_iff_eq_add'.mpr hv⟩

def posts (l : List (Stroke p n E D)) (d : D) :=
  l.map (·.post d)

lemma posts_length (l : List (Stroke p n E D)) (d : D) :
    (posts l d).length = l.length := by simp [posts]

lemma Walk.trail {u v : D → Lat p n E} {l} (h : Walk u l v) (d : D) :
    Post.Trail (u d) (posts l d) (v d) := by
  induction l generalizing u with
  | nil =>
    rw [Walk] at h
    rw [h]
    exact .nil _
  | cons a l ih =>
    rw [Walk] at h
    rw [h.1, posts, List.map_cons, Post.Trail]
    exact ⟨rfl, ih h.2⟩

lemma posts_good {l : List (Stroke p n E D)} (h : ∀ a ∈ l, a.Good b) (d : D) :
    ∀ x ∈ posts l d, x.Good b := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact (h _ ha).post _

namespace Tape
variable {α : Type} {P : (D → α) → Prop}

lemma nil : Tape P fun _ => [] := ⟨[], by simp, by simp⟩

lemma cons {x l} (hx : P x) (hl : Tape P l) : Tape P fun z => x z :: l z := by
  obtain ⟨k, hk, h⟩ := hl
  exact ⟨x::k, by simp [hk], by simpa using And.intro hx h⟩

end Tape

lemma posts_lit {l : List (Stroke p n E X.Pt)} (h : ∀ a ∈ l, X.Analytic a.mer) :
    Tape (Post.Lit X) (posts l) := by
  refine ⟨l.map Stroke.post, by simp [posts, Function.comp_def], ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, h _ ha⟩

lemma posts_trace {l : List (Stroke p n E D)} {f}
    (h : ∀ a ∈ l, a.Good b ∧ ∃ ξ, a.Trace X b r f ξ) :
    ∃ k, Tape (Post.Lit X) k ∧
      ∀ z, List.Forall₂ (Post.Link r) (posts l (f z)) (k z) ∧ ∀ x ∈ k z, x.Good b := by
  induction l with
  | nil => exact ⟨_, .nil, fun _ => ⟨.nil, by simp⟩⟩
  | cons a l ih =>
    obtain ⟨k, hk, ih⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    obtain ⟨ha, ξ, ht⟩ := h a (by simp)
    obtain ⟨g, hg, h⟩ := ht.post ha
    refine ⟨_, .cons hg hk, fun z => ⟨.cons (h z).2.1 (ih z).1, ?_⟩⟩
    simpa using And.intro (h z).1 (ih z).2

lemma Port.posts {N : ℕ} {u : X.Pt → Lat p n E} (h : Port X r N u) :
    ∃ l v, Tape (Post.Lit X) l ∧ Gleam X v ∧
      ∀ z, (l z).length ≤ N ∧ (∀ x ∈ l z, x.Good r) ∧ Post.Trail (u z) (l z) (v z) := by
  obtain ⟨l, hn, hl, g, hg, h⟩ := h
  exact ⟨_, _, posts_lit (l := l) (fun _ ha => (hl _ ha).2), ⟨g, hg, fun _ => rfl⟩,
    fun z => ⟨by rwa [posts_length], posts_good (fun _ ha => (hl _ ha).1) _, h.trail z⟩⟩

structure Tails (p : Nat.Primes) (n : ℕ) (E : Type) where
  spur : List (Post p n E)
  app : List (Post p n E)
  cost : ℝ

namespace Tails

structure Legal (t : Tails p n E) (W : World) : Prop where
  spur : ∀ x ∈ t.spur, x.Good W.P
  app : ∀ x ∈ t.app, x.Good t.cost
  one : t.spur.length ≤ W.N
  two : t.app.length ≤ W.N
  cost : t.cost ∈ Set.Icc 0 W.P

structure Link (W : World) (r : ℝ) (x y : Tails p n E) : Prop where
  spur : (r = W.P ∧ x.spur = []) ∨ List.Forall₂ (Post.Link r) x.spur y.spur
  app : x.app = []
  cost : y.cost ≤ r

structure Lit (X : Sheet p) (t : X.Pt → Tails p n E) : Prop where
  spur : Tape (Post.Lit X) fun z => (t z).spur
  app : Tape (Post.Lit X) fun z => (t z).app
  cost (z w) : (t z).cost = (t w).cost

def blank : Tails p n E := ⟨[], [], 0⟩

lemma blank_legal (h : 0 ≤ W.P) : (blank : Tails p n E).Legal W :=
  ⟨by simp [blank], by simp [blank], Nat.zero_le _, Nat.zero_le _, le_rfl, h⟩

lemma blank_link (h : 0 ≤ r) : Link W r (blank : Tails p n E) blank :=
  ⟨.inr .nil, rfl, h⟩

lemma blank_lit : Lit X fun _ => (blank : Tails p n E) :=
  ⟨.nil, .nil, fun _ _ => rfl⟩

end Tails

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
