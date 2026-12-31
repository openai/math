module

public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Battery calculus for measured abelian evaluations

The same interface is used at windows and at actors with an arithmetic
solution, also in Gauß specialization arguments.

All arrows in the battery calculus are passive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

/-- Evaluation on a passive category, with spectator operation on cuts. -/
structure Palet (N C : Ac) [Tensor N] [Abel C] [Measured C] where
  rank : N → ℝ
  isRank : Spigot.IsRank rank
  unit_rank : rank (tUnit N) = 1
  W : ℝ
  pos : 0 < W
  ev : AF N C
  len_ev (X : N) : len C (ev X) = W * rank X
  wr {X : N} : Sb (ev X) → (Y : N) → Sb (ev (X ⊗ₒ Y))
  sz {X : N} (A : Sb (ev X)) (Y : N) : (len C).sb (wr A Y) = (len C).sb A * rank Y
  sup {X : N} (A A' : Sb (ev X)) (Y : N) : wr (A ⊔ A') Y = wr A Y ⊔ wr A' Y
  push {X X' : N} (f : Mor X X') (A : Sb (ev X)) (Y : N) :
    (ev.map (f ▷ₐ Y)).push (wr A Y) = wr ((ev.map f).push A) Y
  post {X Y Y' : N} (A : Sb (ev X)) (g : Mor Y Y') :
    (ev.map (X ◁ₐ g)).push (wr A Y) ≤ wr A Y'
  assoc {X : N} (A : Sb (ev X)) (Y Z : N) :
    (ev.map (tAssoc X Y Z).hom).push (wr (wr A Y) Z) = wr A (Y ⊗ₒ Z)

namespace Palet

variable {N : Ac} [Tensor N] {X Y Z : N}

/-- Insert a carried multiplier as the second input. -/
def plug {E F : N} (x : Mor E (Y ⊗ₒ F)) (f : Mor (X ⊗ₒ Y) Z) :
    Mor (X ⊗ₒ E) (Z ⊗ₒ F) :=
  X ◁ₐ x ≫ₐ (tAssoc ..).inv ≫ₐ f ▷ₐ F

/-- Use a product arrow on two carried layers. -/
def swim (f : Mor (X ⊗ₒ Y) Z) (E F : N) :
    Mor ((X ⊗ₒ E) ⊗ₒ (Y ⊗ₒ F)) (Z ⊗ₒ (E ⊗ₒ F)) :=
  (tAssoc ..).hom ≫ₐ plug
    ((tAssoc ..).inv ≫ₐ (tBraid E Y).hom ▷ₐ F ≫ₐ (tAssoc ..).hom) f

variable {C : Ac} [Abel C] [Measured C] (G : Palet N C)

abbrev Cut (X : N) := Sb (G.ev X)

def size (A : G.Cut X) := (len C).sb A

def map (f : Mor X Z) (A : G.Cut X) : G.Cut Z := (G.ev.map f).push A
def comap (f : Mor X Z) (B : G.Cut Z) : G.Cut X := (G.ev.map f).pull B

/-- Cost of an arrow on the given input modulo the given output cut. -/
def cost (A : G.Cut X) (g : Mor X Z) (B : G.Cut Z) : ℝ :=
  G.size (G.map g A ⊔ B) - G.size B

def fee (x : Spigot Y) (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) : ℝ :=
  G.cost (G.wr A _) (plug x.val f) (G.wr B _)

/-- Battery can be absorbed after another battery. -/
structure Floats (F : N) : Prop where
  rank : G.rank F = 1
  absorb : ∃ D, G.rank D = 1 ∧ Nonempty (IsoA D (F ⊗ₒ D))

def Leads (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) : Prop :=
  G.map f A ≤ B

structure Moves (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) : Prop where
  iso : f.IsIso
  eq : G.map f A = B

/-- Multiplier through the cut with an output spectator. -/
structure Dives (F : N) (S : G.Cut (Y ⊗ₒ F)) (x : Spigot Y) : Prop where
  rank : G.rank x.carrier = 1
  witness : ∃ D, G.rank D = 1 ∧
    ∃ e : IsoA x.carrier (F ⊗ₒ D),
      G.map (x.val ≫ₐ Y ◁ₐ e.hom ≫ₐ (tAssoc ..).inv) ⊤ ≤ G.wr S D

/-- Dominance in homogeneous-pencil tests (block-diagonal terms not needed
as these reduce to restricting inputs and taking outputs modulo a larger cut). -/
structure Beats (x x' : Spigot Y) : Prop where
  rank : G.rank x.carrier = 1
  rank' : G.rank x'.carrier = 1
  le {X Z : N} (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) :
    G.fee x' A f B ≤ G.fee x A f B

end Palet
end OAI.NumberTheory.Langlands.LatticeModifications
