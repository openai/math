module

public import Mathlib.Order.Lattice
public import Mathlib.Data.Set.Finite.Basic

/-!
# Stencils

Syntax for P8 §72 Fabric: lattice expressions in slots marked by cuts.
The same syntax produces panels, lifted predicates, local window data,
and transposed versions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

/-- `P` indexes slots; `D` indexes cut predicates. -/
inductive Stencil (P D : Type*) where
  | red (p : P) (d : D)
  | join (s t : Stencil P D)
  | meet (s t : Stencil P D)

namespace Stencil

variable {P Q D E : Type*}

/-- All leaves satisfy a property. -/
@[simp] def All (f : P → D → Prop) : Stencil P D → Prop
  | red p d => f p d
  | join s t | meet s t => All f s ∧ All f t

@[simp] def eval {L : Type*} [Lattice L] (f : P → D → L) : Stencil P D → L
  | red p d => f p d
  | join s t => eval f s ⊔ eval f t
  | meet s t => eval f s ⊓ eval f t

@[simp] def map (i : P → Q) (j : D → E) : Stencil P D → Stencil Q E
  | red p d => red (i p) (j d)
  | join s t => join (map i j s) (map i j t)
  | meet s t => meet (map i j s) (map i j t)

@[simp] def marks : Stencil P D → Set P
  | red p _ => {p}
  | join s t | meet s t => marks s ∪ marks t

@[simp] def extent [SemilatticeSup P] : Stencil P D → P
  | red p _ => p
  | join s t | meet s t => extent s ⊔ extent t

variable (s : Stencil P D)

theorem marks_finite : s.marks.Finite := by
  induction s with
  | red => exact Set.finite_singleton _
  | join _ _ h k | meet _ _ h k => exact h.union k

theorem all_mark (f : P → Prop) : s.All (fun p _ => f p) ↔ ∀ p ∈ s.marks, f p := by
  induction s <;> simp_all [or_imp, forall_and]

theorem extent_le [SemilatticeSup P] (p : P) :
    s.extent ≤ p ↔ s.All (fun q _ => q ≤ p) := by
  induction s <;> simp_all

theorem all_map (i : P → Q) (j : D → E) (f : Q → E → Prop) :
    (s.map i j).All f ↔ s.All (fun p d => f (i p) (j d)) := by
  induction s <;> simp_all

theorem eval_map {L : Type*} [Lattice L] (i : P → Q) (j : D → E) (f : Q → E → L) :
    (s.map i j).eval f = s.eval (fun p d => f (i p) (j d)) := by
  induction s <;> simp_all

variable {s}

theorem All.mono {f g : P → D → Prop} (h : s.All f) (m : ∀ p d, f p d → g p d) : s.All g := by
  induction s with
  | red => exact m _ _ h
  | join _ _ i j | meet _ _ i j => exact ⟨i h.1,j h.2⟩

theorem All.and {f g : P → D → Prop} (h : s.All f) (k : s.All g) :
    s.All (fun p d => f p d ∧ g p d) := by
  induction s with
  | red => exact ⟨h,k⟩
  | join _ _ i j | meet _ _ i j => exact ⟨i h.1 k.1,j h.2 k.2⟩

theorem All.exists_of_map (i : Q → P) (j : E → D)
    (h : s.All (fun p d => p ∈ Set.range i ∧ d ∈ Set.range j)) :
    ∃ t, map i j t = s := by
  induction s with
  | red =>
    obtain ⟨⟨q,rfl⟩,⟨e,rfl⟩⟩ := h
    exact ⟨red q e,rfl⟩
  | join _ _ x y =>
    obtain ⟨a,rfl⟩ := x h.1
    obtain ⟨b,rfl⟩ := y h.2
    exact ⟨join a b,rfl⟩
  | meet _ _ x y =>
    obtain ⟨a,rfl⟩ := x h.1
    obtain ⟨b,rfl⟩ := y h.2
    exact ⟨meet a b,rfl⟩

universe u

theorem finite_marks {P : Type u} (s : Stencil P D) {f : P → Prop}
    (h : s.All (fun p _ => f p)) :
    ∃ (I : Type u) (_ : Finite I) (i : I → P) (t : Stencil I D),
      (∀ a, f (i a)) ∧ t.map i id = s := by
  have l : s.All (fun p _ => p ∈ s.marks) := (s.all_mark _).mpr fun _ => id
  obtain ⟨t,ht⟩ := All.exists_of_map (Subtype.val : s.marks → P) id
    (l.mono fun p d hp => ⟨⟨⟨p,hp⟩,rfl⟩,⟨d,rfl⟩⟩)
  exact ⟨s.marks, s.marks_finite, _, t, (fun a => (s.all_mark f).mp h _ a.2), ht⟩

end Stencil
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
