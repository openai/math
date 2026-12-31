module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw.SupportMany

/-!
# Accruing by support

A ruler for reading the polynomial salary of an article at a script by **support
recipes** à la MS `collapse`, `caps`: disassemble it by a finite tree of triangles,
to pieces each on which at least one prescription in the script works.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory Limits Collapse

variable {D : Desk}

/-- Disassembly then differentiation. Parameterized by two oracles:
taking Euler polynomials, and testing for support. -/
inductive Accrue (C : TriCat) (on : D.E → C → Prop)
    (polynomial : C → D.Poly → Prop) (s : D.Script) : C → D.Poly → Prop
  | zero {X} : IsZero X → Accrue C on polynomial s X 0
  | leaf {e a X p} : (e, a) ∈ s → on e X → polynomial X p →
      Accrue C on polynomial s X (Euler.diff a p)
  | fork {X Y Z p q} : C.ext X Y Z →
      Accrue C on polynomial s X p → Accrue C on polynomial s Z q →
      Accrue C on polynomial s Y (p + q)

variable {C : TriCat} {S : D.E → C → Prop} {χ : C → D.Poly}

theorem breaks (law : D.Laws C S χ) (s : D.Script) (B : C → Prop)
    (leaf : ∀ ⦃e a X⦄, (e, a) ∈ s → S e X → B X)
    (zero : ∀ ⦃X⦄, IsZero X → B X)
    (fork : ∀ ⦃X Y Z⦄, B X → B Z → C.ext X Y Z → B Y) :
    S (s.map Prod.fst).sum ≤ B := by
  induction s with
  | nil =>
      simpa using (show S 0 ≤ B from fun _ k => zero (law.zero k))
  | cons h t ih =>
      have ht : S (t.map Prod.fst).sum ≤ B :=
        ih (fun _ _ _ m => leaf (List.mem_cons_of_mem _ m))
      rw [List.map_cons, List.sum_cons]
      intro X x
      exact (law.glue [] h.1 _).gen B fork
        (fun _ k => leaf List.mem_cons_self k.1)
        (fun _ k => ht _ k.1)
        X ⟨x,trivial⟩

theorem accrue_iff {on : D.E → C → Prop} {polynomial : C → D.Poly → Prop}
    (law : D.Laws C S χ) (top : ∀ X, S D.top X) {s : D.Script} (hs : D.Sound s)
    {W} (r : D.Reads C S χ s W)
    (pos : ∀ e X, on e X ↔ S e X)
    (poly : ∀ X p, polynomial X p ↔ χ X = p) (X p) :
    Accrue C on polynomial s X p ↔ W X = p := by
  have z {Y} (y : IsZero Y) := SupportLaw.zero_of_addOn r.add (top _) y
  have sum {A B E} := @r.add A B E (top _) (top _) (top _)
  constructor
  · intro t
    induction t with
    | zero k => exact z k
    | leaf m k q => rw [r.piece m _ ((pos _ _).1 k), (poly _ _).1 q]
    | fork e _ _ i j => rw [sum e, i, j]
  rintro rfl
  refine breaks law s (fun Y => Accrue C on polynomial s Y (W Y)) ?_ ?_ ?_
    X (law.mono hs.cover _ (top X))
  · intro _ _ _ m k
    rw [r.piece m _ k]
    exact .leaf m ((pos _ _).2 k) ((poly _ _).2 rfl)
  · intro Y y
    rw [z y]
    exact .zero y
  · intro _ _ _ i j e
    rw [sum e]
    exact .fork e i j

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
