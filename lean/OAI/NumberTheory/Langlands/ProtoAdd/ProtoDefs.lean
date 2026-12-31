module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Data.EReal.Basic

/-!
# Additive input of the arithmetic envelope

Common algebra of
* Paper 1, "Abelian envelope";
* Paper 7, "Intervals and integral maps" (Wave, Arithmetic rank sections).

We work directly with subobjects of a generic abelian category `G`.
The symbols stand for putative bundles over specified generic objects, and `d` stands for
the degree of a cut, i.e. generic subobject (allowed to be minus infinity). Symbols have
binary sum; we ask split degree additivity, invariance under (outer) associativity and
symmetry, and diagonal integrality. These mild conditions, plus supermodularity,
already allow us to perform additive bundle constructions.

Tensors, positivity properties, rank, local metric data etc. are orthogonal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u

/-- Symbol degrees (additive envelope input). -/
structure ProtoAdd (G : Ac.{u}) [Abel G] where
  Sym : G → Type u
  nil : Sym 0
  plus : {X Y : G} → Sym X → Sym Y → Sym (bip X Y)
  d : {X : G} → Sym X → Sb X → EReal
  d_ne_top : ∀ {X} (x : Sym X) (U : Sb X), d x U ≠ ⊤
  d_bot : ∀ {X} (x : Sym X), d x ⊥ = 0
  d_top_ne_bot : ∀ {X} (x : Sym X), d x ⊤ ≠ ⊥
  d_super : ∀ {X} (x : Sym X) (U V : Sb X),
    d x U + d x V ≤ d x (U ⊔ V) + d x (U ⊓ V)
  d_plus : ∀ {X Y} (x : Sym X) (y : Sym Y) (U : Sb X) (V : Sb Y),
    d (plus x y) (U.prod V) = d x U + d y V
  d_swap : ∀ {X Y} (x : Sym X) (y : Sym Y) (U : Sb (bip X Y)),
    d (plus y x) ((bip.swap X Y).hom.push U) = d (plus x y) U
  d_assoc : ∀ {X Y Z} (x : Sym X) (y : Sym Y) (z : Sym Z) (U : Sb (bip (bip X Y) Z)),
    d (plus x (plus y z)) ((bip.assoc X Y Z).hom.push U) = d (plus (plus x y) z) U
  d_diag : ∀ {X} (x : Sym X), d x ⊤ ≤ d (plus x x) (aid X).graph

namespace ProtoAdd

variable {G : Ac} [Abel G] (P : ProtoAdd G) {X Y : G}

attribute [simp] d_bot d_plus

/-- Generic map integral (graph criterion). -/
def Intg (x : P.Sym X) (y : P.Sym Y) (f : Mor X Y) : Prop :=
  P.d x ⊤ ≤ P.d (P.plus x y) f.graph

/-- An isomorphism is integral both ways. -/
def Respects (x : P.Sym X) (y : P.Sym Y) (e : IsoA X Y) : Prop :=
  P.Intg x y e.hom ∧ P.Intg y x e.inv

/-- Real total degree. -/
def deg (x : P.Sym X) : ℝ :=
  (P.d x ⊤).toReal

end ProtoAdd
end OAI.NumberTheory.Langlands
