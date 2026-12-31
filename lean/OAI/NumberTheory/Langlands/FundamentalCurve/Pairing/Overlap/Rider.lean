module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-!
# Arithmetic underlay for overlap

Minimal data: no alignment, window or height-on-family compatibility,
just pole accounting on individual arrows and tensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

/-- Interpret wires on an arithmetic (the relevant part of an engine). -/
structure Rider (W : Wires A k) (R : Arith) where
  gen : AF W.C R.G
  form (X : W.C) : Arith.Form (gen X)

namespace Rider

variable (r : Rider W R)

def Reads : Prop :=
  ∀ {X Y : W.C} {f : Mor X Y}, W.score.rat f →
    (r.form X).pole (r.form Y) (r.gen.map f) = ENNReal.ofReal (W.score.height f)

def Tensorial : Prop :=
  ∀ X Y, ∃ i : IsoA (r.gen X ⊗ₒ r.gen Y) (r.gen (X ⊗ₒ Y)),
    ((r.form X).tensor (r.form Y)).reframe i = r.form (X ⊗ₒ Y) ∧
    ∀ (f : Mor X X) (g : Mor Y Y),
      (r.gen.map f ⊗ₐ r.gen.map g) ≫ₐ i.hom = i.hom ≫ₐ r.gen.map (f ⊗ₐ g)

end Rider

/-- Cost object in an arbitrary representative. -/
abbrev loss (U : R.Bundle) (f : Mor U.gen U.gen) : R.C := (U.domain U f).quot

/-- A witness that two arrows incur losses at disjoint places,
expressed by vanishing tensor product of loss objects. -/
def Rider.Foreign (r : Rider W R) {X Y : W.C} (f : Mor X X) (g : Mor Y Y) : Prop :=
  ∃ (U : Arith.Frame (r.gen X)) (V : Arith.Frame (r.gen Y)),
    U.bundle.form = r.form X ∧ V.bundle.form = r.form Y ∧
    IsZeroA (loss U.bundle (r.gen.map f) ⊗ₒ loss V.bundle (r.gen.map g))

/-- A class of admissible actors on a wire, containing the two directions
of the isomorphism and stable under squaring. -/
structure Admits {X : W.C} (p : Mor X X → Prop) (f : IsoA X X) : Prop where
  hom : p f.hom
  inv : p f.inv
  sq {a} : p a → p (a ≫ₐ a)
  rat {a} : p a → W.score.rat a

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
