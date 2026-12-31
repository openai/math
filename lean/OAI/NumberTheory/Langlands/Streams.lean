module

public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Routing active strings

Reduce the equality of two composites on an active category by
recoupling the intermediate wires past the same active gates in order
on each side.

The tactic takes one term per gate for the recoupling arrow between
the bypass wires on each side. Goals left over are passive equations,
typically for `strings`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Active.Stream

open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C}
variable (A : Active F) {W X Y Z : N}

/-- Flatten a nested whisker. -/
theorem flat (f : Mor (F X) (F Y)) (Z W : N) :
    A.wr (A.wr f Z) W =
      F.map (tAssoc _ _ _).hom ≫ₐ A.wr f (Z ⊗ₒ W) ≫ₐ F.map (tAssoc _ _ _).inv := by
  rw [← Mor.seq_assoc, ← A.wr_assoc]
  simp only [Mor.seq_assoc, ← AF.map_seq]
  simp

/-- Insert a whisker bypassing the unit. -/
theorem pad (f : Mor (F X) (F Y)) :
    f = F.map (tRUnit _).inv ≫ₐ A.wr f (tUnit _) ≫ₐ F.map (tRUnit _).hom := by
  rw [A.wr_unit, ← Mor.seq_assoc, ← F.map_seq]
  simp

def Frame (_A : Active F)
    (p : Mor W X) (q : Mor W Y)
    (f : Mor (F X) (F Z)) (g : Mor (F Y) (F Z)) :=
  F.map p ≫ₐ f = F.map q ≫ₐ g

theorem boot {f g : Mor (F X) (F Z)}
    (h : Frame A (aid _) (aid _) (f ≫ₐ F.map (aid _)) (g ≫ₐ F.map (aid _))) : f = g := by
  simpa [Frame] using h

variable {A} {X' Y' : N}

section
variable {p : Mor W X} {q : Mor W Y}

theorem left {s : Mor X X'} {f : Mor (F X') (F Z)} {g : Mor (F Y) (F Z)}
    (h : Frame A (p ≫ₐ s) q f g) :
    Frame A p q (F.map s ≫ₐ f) g := by
  simpa [Frame] using h

theorem right {s : Mor Y Y'} {f : Mor (F X) (F Z)} {g : Mor (F Y') (F Z)}
    (h : Frame A p (q ≫ₐ s) f g) :
    Frame A p q f (F.map s ≫ₐ g) := by
  simpa [Frame] using h

theorem finish {s : Mor X Z} {t : Mor Y Z} (h : p ≫ₐ s = q ≫ₐ t) :
    Frame A p q (F.map s) (F.map t) := by
  simpa [Frame] using congrArg F.map h

theorem padleft {s : Mor (F X) (F X')} {f : Mor (F X') (F Z)} {g : Mor (F Y) (F Z)}
    (h : Frame A (p ≫ₐ (tRUnit _).inv) q
      (A.wr s (tUnit _) ≫ₐ F.map (tRUnit _).hom ≫ₐ f) g) :
    Frame A p q (s ≫ₐ f) g := by
  rw [pad A s]
  simpa [Frame] using h

theorem padright {s : Mor (F Y) (F Y')} {f : Mor (F X) (F Z)} {g : Mor (F Y') (F Z)}
    (h : Frame A p (q ≫ₐ (tRUnit _).inv) f
      (A.wr s (tUnit _) ≫ₐ F.map (tRUnit _).hom ≫ₐ g)) :
    Frame A p q f (s ≫ₐ g) := by
  rw [pad A s]
  simpa [Frame] using h

end

section
variable {s : Mor (F X) (F Y)}
  {p : Mor W (X ⊗ₒ X')} {q : Mor W (X ⊗ₒ Y')}
  {f : Mor (F (Y ⊗ₒ X')) (F Z)} {g : Mor (F (Y ⊗ₒ Y')) (F Z)}

theorem split (d : Mor X' Y')
    (h : Frame A (aid _) (Y ◁ₐ d) f g) (a : p ≫ₐ X ◁ₐ d = q) :
    Frame A p q (A.wr s X' ≫ₐ f) (A.wr s Y' ≫ₐ g) := by
  unfold Frame at *
  simp at h
  rw [h, ← a, F.map_seq, Mor.seq_assoc]
  congr 1
  rw [← Mor.seq_assoc, A.wr_natural, Mor.seq_assoc]

theorem back (d : Mor Y' X')
    (h : Frame A (Y ◁ₐ d) (aid _) f g) (a : q ≫ₐ X ◁ₐ d = p) :
    Frame A p q (A.wr s X' ≫ₐ f) (A.wr s Y' ≫ₐ g) :=
  Eq.symm (split d (Eq.symm h) a)

end

-- Identity rules tagging a frame with the desired shape.
theorem guardLeft {s : Mor (F X) (F X')} {p : Mor W (X ⊗ₒ Y')} {q : Mor W Y}
    {f : Mor (F (X' ⊗ₒ Y')) (F Z)} {g : Mor (F Y) (F Z)}
    (h : Frame A p q (A.wr s Y' ≫ₐ f) g) : Frame A p q (A.wr s Y' ≫ₐ f) g := h

theorem guardRight {s : Mor (F Y) (F Y')} {p : Mor W X} {q : Mor W (Y ⊗ₒ X')}
    {f : Mor (F X) (F Z)} {g : Mor (F (Y' ⊗ₒ X')) (F Z)}
    (h : Frame A p q f (A.wr s X' ≫ₐ g)) : Frame A p q f (A.wr s X' ≫ₐ g) := h

end OAI.NumberTheory.Langlands.Active.Stream

namespace OAI.NumberTheory.Langlands.Ac
open Active.Stream

scoped syntax "stream_passive" : tactic

macro_rules
| `(tactic| stream_passive) => `(tactic|
    repeat first
    | with_reducible apply Active.Stream.left
    | with_reducible apply Active.Stream.right)

scoped syntax "stream_step " term : tactic

macro_rules
| `(tactic| stream_step $d) => do
    let step ← match d with
    | `(-$d) => `(tactic| refine back $d ?_ ?_)
    | _ => `(tactic| refine Active.Stream.split $d ?_ ?_)
    `(tactic|
        (stream_passive
         first
         | with_reducible apply guardLeft
         | apply padleft
         first
         | with_reducible apply guardRight
         | apply padright
         $step:tactic))

/--
Flatten active equations, then recouple bypass wires past the active gates.

`streams A [d₁, …]` takes the Active `A`, and, for each active gate pair
in order, an arrow from the bypass object on the LHS to the bypass
object on the RHS (or `- (d)` to use `d` in reverse direction).
The bypass object for a gate is all the whiskered objects around it
(innermost to outermost); for a bare gate, it's the unit.
Only leaves passive equations; try `strings`.

Expose expression as products via `≫ₐ`, `A.wl`, `A.wr`, `A.map`.
Gate means any atom not syntactically a passive literal `F.map f`.
-/
scoped syntax "streams " term:max " [" term,* "]" : tactic

macro_rules
| `(tactic| streams $a [$d,*]) => `(tactic|
    (apply boot $a
     try simp only [Active.map, Active.wl, Active.wr_seq, Active.wr_passive,
       flat, Mor.seq_assoc]
     $[stream_step $d]*
     stream_passive
     apply Active.Stream.finish))

end OAI.NumberTheory.Langlands.Ac
