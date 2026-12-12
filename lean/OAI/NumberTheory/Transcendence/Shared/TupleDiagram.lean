module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Zorn

/-! # Compactness of tuple diagrams

A diagram assigns to each finite tuple of variables the allowed set of
values. Think: solutions to all equations supported entirely inside the
tuple. There are compatibility conditions on restriction.

We prove a compactness principle of descending-chain-condition type:
the image of all simultaneous solutions in any given tuple already
coincides with the image of the allowed set for a sufficiently large
finite tuple.

No countability is needed. An application is when variables range over
affine algebraic groups, allowed sets are algebraic subgroups, and we
use closedness of images.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {I : Type*}

/-- For each finite tuple `v` of variables in `I`, the allowed assignments
`allow v`. -/
structure TupleDiagram (X : I → Type*) where
  allow {α : Type} [Finite α] (v : α → I) : Set (∀ a, X (v a))
  reindex {α β : Type} [Finite α] [Finite β] {v : α → I} {x : ∀ a, X (v a)}
    (hx : x ∈ allow v) (f : β → α) : (fun b ↦ x (f b)) ∈ allow (v ∘ f)
  diagonal {i : I} {x : Bool → X i} (hx : x ∈ allow (fun _ ↦ i)) : x false = x true

namespace TupleDiagram

open Set

variable {X : I → Type*} (D : TupleDiagram X)
variable {α β : Type} [Finite α] [Finite β]

/-- Global solution set. -/
def solutions : Set (∀ i, X i) :=
  {g | ∀ ⦃α : Type⦄ [Finite α] (v : α → I), (fun a ↦ g (v a)) ∈ D.allow v}

/-- Projection allowing additional variables. -/
def projection (v : α → I) (w : β → I) : Set (∀ a, X (v a)) :=
  (fun x a ↦ x (Sum.inl a)) '' D.allow (Sum.elim v w)

/-- A fiber of such a projection, letting one variable range. -/
noncomputable def fiber (i : I) (v : α → I) (x : ∀ a, X (v a)) (w : β → I) : Set (X i) :=
  (fun y ↦ Sum.rec (motive := fun a ↦ X (Sum.elim (fun _ ↦ i) v a)) (fun _ : Unit ↦ y) x) ⁻¹'
    D.projection (Sum.elim (fun _ ↦ i) v) w

/-- Descending chain conditions on projections and on their fibers. -/
structure DCC : Prop where
  projection {α : Type} [Finite α] (v : α → I) :
    Set.WellFoundedOn
      {s | ∃ β : Type, ∃ _ : Finite β, ∃ w : β → I, s = D.projection v w}
      (· < ·)
  fiber (i : I) :
    Set.WellFoundedOn
      {s | ∃ α β : Type, ∃ _ : Finite α, ∃ _ : Finite β,
        ∃ v x, ∃ w : β → I, s = D.fiber i (v : α → I) x w}
      (· < ·)

theorem image_solutions_subset (v : α → I) (w : β → I) :
    (fun g a ↦ g (v a)) '' D.solutions ⊆ D.projection v w := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, hg _, rfl⟩

end TupleDiagram
end OAI.NumberTheory.Transcendence

end -- public section

namespace OAI.NumberTheory.Transcendence.TupleDiagram

open Set

variable {I : Type*} {X : I → Type*} (D : TupleDiagram X)
variable {α β α' β' : Type} [Finite α] [Finite β] [Finite α'] [Finite β']

-- For reindexing arguments we pack together the name of a variable and
-- a value, calling it a pin.
def pins (p : α → Sigma X) : Prop :=
  (fun a ↦ (p a).snd) ∈ D.allow (Sigma.fst ∘ p)

def fits (p : α → Sigma X) (w : β → I) : Prop :=
  (fun a ↦ (p a).snd) ∈ D.projection (Sigma.fst ∘ p) w

lemma pins_subset {p : α → Sigma X} {p' : α' → Sigma X}
    (h : range p' ⊆ range p) (hp : D.pins p) : D.pins p' := by
  choose f hf using range_subset_iff.mp h
  rw [← show p ∘ f = p' from funext hf]
  exact D.reindex hp f

lemma fits_of_pins {p : α → Sigma X} {w : β → I}
    (q : α' → Sigma X) (hq : D.pins q) (hp : range p ⊆ range q)
    (hw : range w ⊆ range (Sigma.fst ∘ q)) : D.fits p w := by
  choose g hg using range_subset_iff.mp hw
  rw [← show (Sigma.fst ∘ q) ∘ g = w from funext hg]
  let v := Sum.elim (Sigma.fst ∘ p) ((Sigma.fst ∘ q) ∘ g)
  let x : ∀ a, X (v a) := fun a ↦ Sum.rec (fun a ↦ (p a).snd) (fun b ↦ (q (g b)).snd) a
  refine ⟨x, D.pins_subset (p' := fun a ↦ ⟨v a, x a⟩) ?_ hq, rfl⟩
  rintro _ ⟨a | b, rfl⟩
  · exact hp (mem_range_self a)
  · exact mem_range_self (g b)

lemma fits_elim {p : α → Sigma X} {w : β → I} (hp : D.fits p w) :
    ∃ q : α ⊕ β → Sigma X, D.pins q ∧ range p ⊆ range q ∧ range w ⊆ range (Sigma.fst ∘ q) := by
  obtain ⟨x, hx, xp⟩ := hp
  refine ⟨fun a ↦ ⟨_, x a⟩, hx, range_subset_iff.mpr (fun a ↦ ⟨Sum.inl a, ?_⟩),
    range_subset_iff.mpr (fun b ↦ ⟨Sum.inr b, rfl⟩)⟩
  exact congrArg (Sigma.mk (p a).fst) (congrFun xp a)

lemma fits_subset {p : α → Sigma X} {p' : α' → Sigma X} {w : β → I} {w' : β' → I}
    (hp : range p' ⊆ range p) (hw : range w' ⊆ range w)
    (h : D.fits p w) : D.fits p' w' := by
  obtain ⟨q, hq, h₁, h₂⟩ := D.fits_elim h
  exact D.fits_of_pins q hq (hp.trans h₁) (hw.trans h₂)

lemma projection_anti (v : α → I) {w : β → I} {w' : β' → I} (hw : range w' ⊆ range w) :
    D.projection v w ⊆ D.projection v w' :=
  fun {x} ↦ D.fits_subset (p := fun a ↦ ⟨v a, x a⟩) (Subset.refl _) hw

/-- A compatible partial solution (represented by its graph). -/
def Good (s : Set (Sigma X)) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : α → Sigma X), range p ⊆ s →
    ∀ ⦃β : Type⦄ [Finite β] (w : β → I), D.fits p w

lemma pins_of_good {s : Set (Sigma X)} (hs : D.Good s)
    (p : α → Sigma X) (hp : range p ⊆ s) : D.pins p := by
  obtain ⟨q, hq, h, -⟩ := D.fits_elim (hs p hp Empty.elim)
  exact D.pins_subset h hq

/-- Possible values at one variable given a finite number of existing
pins and of auxiliary variables. -/
def options (i : I) (p : α → Sigma X) (w : β → I) : Set (X i) :=
  D.fiber i (Sigma.fst ∘ p) (fun a ↦ (p a).snd) w

lemma options_iff {i : I} {p : α → Sigma X} {w : β → I} {y : X i} :
    y ∈ D.options i p w ↔ D.fits (Sum.elim (fun _ : Unit ↦ ⟨i, y⟩) p) w := by
  let v := Sum.elim (fun _ : Unit ↦ i) (Sigma.fst ∘ p)
  let x : ∀ a, X (v a) := fun a ↦ Sum.rec (fun _ ↦ y) (fun a ↦ (p a).snd) a
  have e : Sum.elim (fun _ : Unit ↦ ⟨i, y⟩) p = (fun a ↦ (⟨v a, x a⟩ : Sigma X)) :=
    funext (by rintro (_ | _) <;> rfl)
  rw [e]
  rfl

lemma options_anti (i : I) {p : α → Sigma X} {p' : α' → Sigma X} {w : β → I} {w' : β' → I}
    (hp : range p' ⊆ range p) (hw : range w' ⊆ range w) :
    D.options i p w ⊆ D.options i p' w' := by
  intro y hy
  refine D.options_iff.mpr (D.fits_subset ?_ hw (D.options_iff.mp hy))
  rw [Set.Sum.elim_range, Set.Sum.elim_range]
  exact union_subset_union (Subset.refl _) hp

lemma options_nonempty {s : Set (Sigma X)} (hs : D.Good s)
    (i : I) (p : α → Sigma X) (hp : range p ⊆ s) (w : β → I) : (D.options i p w).Nonempty := by
  obtain ⟨q, hq, h, h'⟩ := D.fits_elim (hs p hp (Sum.elim (fun _ : Unit ↦ i) w))
  rw [Set.Sum.elim_range, union_subset_iff] at h'
  obtain ⟨a, rfl⟩ := h'.1 (mem_range_self ())
  refine ⟨(q a).snd, D.options_iff.mpr (D.fits_of_pins q hq ?_ h'.2)⟩
  rw [Set.Sum.elim_range]
  exact union_subset (range_subset_iff.mpr fun _ ↦ mem_range_self a) h

lemma extend_good (dcc : D.DCC) {s : Set (Sigma X)} (hs : D.Good s) (i : I) :
    ∃ y : X i, D.Good (insert ⟨i, y⟩ s) := by
  let opts : Set (Set (X i)) :=
    {t | ∃ α β : Type, ∃ _ : Finite α, ∃ _ : Finite β, ∃ p : α → Sigma X, range p ⊆ s ∧
      ∃ w : β → I, t = D.options i p w}
  have hwf : opts.WellFoundedOn (· < ·) := by
    apply (dcc.fiber i).subset
    rintro t ⟨α, β, _, _, p, -, w, rfl⟩
    exact ⟨α, β, inferInstance, inferInstance, _, _, w, rfl⟩
  obtain ⟨_, ⟨α, β, inst, inst', p, hp, v, rfl⟩, hmin⟩ := hwf.exists_minimal
    ⟨_, Empty, Empty, inferInstance, inferInstance, Empty.elim,
      (range_subset_iff.mpr (by rintro ⟨⟩)), Empty.elim, rfl⟩
  obtain ⟨y, hy⟩ := D.options_nonempty hs i p hp v
  refine ⟨y, ?_⟩
  intro α' _ q hq β' _ w
  let pq := Sum.elim p (fun a : { a // q a ∈ s } ↦ q a.val)
  let vw := Sum.elim v w
  have hy' : y ∈ D.options i pq vw := by
    apply hmin ?_ (D.options_anti i
      (range_subset_iff.mpr (fun a ↦ ⟨Sum.inl a, rfl⟩))
      (range_subset_iff.mpr (fun b ↦ ⟨Sum.inl b, rfl⟩))) hy
    exact ⟨_, _, inferInstance, inferInstance, pq,
      (by rw [Set.Sum.elim_range]; exact union_subset hp (range_subset_iff.mpr fun a ↦ a.prop)),
      vw, rfl⟩
  apply D.fits_subset ?_ (range_subset_iff.mpr (fun b ↦ ⟨Sum.inr b, rfl⟩)) (D.options_iff.mp hy')
  rw [Set.Sum.elim_range, Set.Sum.elim_range]
  rintro _ ⟨a, rfl⟩
  rcases hq (mem_range_self a) with h | h
  · exact Or.inl ⟨(), h.symm⟩
  · exact Or.inr (Or.inr ⟨⟨a, h⟩, rfl⟩)

lemma solve_good (dcc : D.DCC) {s : Set (Sigma X)} (hs : D.Good s) :
    ∃ g ∈ D.solutions, ∀ p ∈ s, g p.1 = p.2 := by
  have key : ∃ m, s ⊆ m ∧ Maximal D.Good m := by
    apply zorn_subset_nonempty {s | D.Good s} _ s hs
    intro c hc hdir hne
    refine ⟨⋃₀ c, ?_, fun t ht ↦ subset_sUnion_of_mem ht⟩
    intro α _ p hp
    obtain ⟨t, ht, hp⟩ := hdir.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      (finite_range p) hp
    exact hc ht p hp
  obtain ⟨m, hm, h, hmax⟩ := key
  have hex (i : I) : ∃ y, (⟨i, y⟩ : Sigma X) ∈ m := by
    obtain ⟨y, hy⟩ := D.extend_good dcc h i
    exact ⟨y, hmax hy (subset_insert _ _) (mem_insert _ _)⟩
  choose g hg using hex
  refine ⟨g, ?_, ?_⟩
  · intro α _ v
    exact D.pins_of_good h (fun a ↦ ⟨v a, g (v a)⟩)
      (range_subset_iff.mpr fun _ ↦ hg _)
  · rintro ⟨i, y⟩ hy
    let x : Bool → X i := fun b ↦ cond b y (g i)
    exact D.diagonal (x := x) (D.pins_of_good h (fun b ↦ ⟨i, x b⟩)
      (range_subset_iff.mpr (by rintro (_ | _); exact hg i; exact hm hy)))

/-- Exact finite projection theorem: simultaneous solution values
coincide with allowed values after adding finitely many variables. -/
public theorem finite_projection (dcc : D.DCC) (v : α → I) :
    ∃ n, ∃ w : Fin n → I, (fun g a ↦ g (v a)) '' D.solutions = D.projection v w := by
  obtain ⟨_, ⟨β, hβ, w, rfl⟩, hmin⟩ := (dcc.projection v).exists_minimal
    ⟨_, Empty, inferInstance, Empty.elim, rfl⟩
  let := Fintype.ofFinite β
  refine ⟨_, w ∘ (Fintype.equivFin β).symm, Subset.antisymm (D.image_solutions_subset ..) ?_⟩
  intro x hx
  have hx' : x ∈ D.projection v w := D.projection_anti v (by simp [range_comp]) hx
  let p : α → Sigma X := fun a ↦ ⟨v a, x a⟩
  have hp : D.Good (range p) := by
    intro _ _ q hq γ _ u
    have hx'' : D.fits p (Sum.elim w u) :=
      hmin (y := D.projection v (Sum.elim w u)) ⟨_, inferInstance, _, rfl⟩
        (D.projection_anti v (by rw [Set.Sum.elim_range]; exact subset_union_left)) hx'
    exact D.fits_subset hq (by rw [Set.Sum.elim_range]; exact subset_union_right) hx''
  obtain ⟨g, hg, hg'⟩ := D.solve_good dcc hp
  exact ⟨g, hg, funext fun a ↦ hg' _ (mem_range_self a)⟩

end OAI.NumberTheory.Transcendence.TupleDiagram
