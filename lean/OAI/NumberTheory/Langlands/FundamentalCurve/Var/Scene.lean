module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Scenes: system of section relations on all machines

Geometry kernel. We only request monotonicity under adding pins, equivariance,
disjoint product. Separate stronger condition "Meet" for pinned evaluations
with disjoint hook supports.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Abel N] [Tensor N]
variable {P : Palette N} {A : Shape}

/-- Scene of section relations in an abelian tensor category. -/
structure Scene (P : Palette N) where
  rel (m : Machine P) : Sb m.amb


/-- Disjoint mounting footprints. -/
def Apart (c d : Loom P A) :=
  ∀ i j s t, (c.lab i).hook s ≠ (d.lab j).hook t

/-- Right amplifier inside a cut with passive coefficient. -/
def wing {X E Y : N} (U : Sb (X ⊗ₒ E)) (V : Sb Y) : Sb (X ⊗ₒ E ⊗ₒ Y) :=
  (tAssoc ..).hom.push (U.tensor V)

def flipWing {X E F : N} (U : Sb (X ⊗ₒ E ⊗ₒ F)) : Sb (X ⊗ₒ F ⊗ₒ E) :=
  (X ◁ₐ (tBraid E F).hom).push U

namespace Scene

variable (S : Scene P)

/-- Section relation for added pins. -/
def link (m : Machine P) (c : Loom P m.A) : Sb (m.amb ⊗ₒ cash c) :=
  (m.onTake c).inv.push (S.rel (m.take c))

structure Sound : Prop where
  iso {m n : Machine P} (e : m.Iso n) :
    e.coh.hom.push (S.rel m) = S.rel n
  pair (m n : Machine P) :
    (m.onPair n).hom.push ((S.rel m).tensor (S.rel n)) = S.rel (m.pair n)
  empty (A : Shape) : S.rel (.empty P A) = ⊤
  le (m : Machine P) (c : Loom P m.A) :
    S.link m c ≤ (S.rel m).tensor ⊤

def Meet : Prop :=
  ∀ (m : Machine P) (c d : Loom P m.A), Apart c d →
    S.link m (c.pair d) = wing (S.link m c) ⊤ ⊓ flipWing (wing (S.link m d) ⊤)

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
