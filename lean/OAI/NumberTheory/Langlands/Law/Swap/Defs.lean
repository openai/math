module

public import OAI.NumberTheory.Langlands.PortArray
public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
public import OAI.NumberTheory.Langlands.Port.Sub
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.NFlag.NFlag

/-!
# Exchange of two tensor positions: conventions

`Word` describes a tensor product. Allowed PP constructions in such
a product are defined using `Syntax`. `Kit.Exchange` is the conclusion
of the theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Ctx

/-- Slots in a tensor product, identified by labels. -/
inductive Label
| target (side : Bool)
| seed
| scalar (I : Type) [Finite I]

abbrev Word := Ctx Label

variable {A : Ac.{0}} [Abel A] [QLinear A]

/-- An allowed set of operators and PP subobjects. We say a cut can be
constructed from certain generators if it's allowed by *all* such
systems allowing those generators (i.e., least closure). -/
structure Syntax (X : A) where
  writes : Mor X X → Prop
  plus : ∀ {a b}, writes a → writes b → writes (a+b)
  comp : ∀ {a b}, writes a → writes b → writes (a ≫ₐ b)
  rat (q : ℚ) : writes (q • aid X)
  reads : ∀ {I : Type} [Finite I], Sb (copies I X) → Prop
  bot (I : Type) [Finite I] : reads (⊥ : Sb (copies I X))
  inf {I : Type} [Finite I] {U V : Sb (copies I X)} :
    reads U → reads V → reads (U ⊓ V)
  sup {I : Type} [Finite I] {U V : Sb (copies I X)} :
    reads U → reads V → reads (U ⊔ V)
  push {I J : Type} [Finite I] [Finite J]
    (f : Mor (copies I X) (copies J X)) :
    (∀ j i, writes (bipro.entry f j i)) → ∀ {U}, reads U → reads (f.push U)
  pull {I J : Type} [Finite I] [Finite J]
    (f : Mor (copies I X) (copies J X)) :
    (∀ j i, writes (bipro.entry f j i)) → ∀ {V}, reads V → reads (f.pull V)

variable {ι : Type}

structure Kit {H : Bool → A} (op : ∀ s, ι → Mor (H s) (H s)) where
  P : A
  I : Type
  [fin : Fintype I]
  n : ℕ
  flag : NFlag n (Sb (copies I P))

attribute [instance] Kit.fin

namespace Kit
variable [Tensor A]
  {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)} (K : Kit op)

/-- Semantics of labels. -/
abbrev label : Label → A
  | .target s => H s
  | Label.seed => K.P
  | @Label.scalar I _ => copies.Reg A I

abbrev obj (T : Word) : A := T.eval K.label
abbrev seat {T R : Word} (e : Emb T R) : Port (K.obj T) (K.obj R) := e.port K.label

/-- Designated target slots. -/
abbrev Active (T : Word) := ∀ s, Emb (.leaf (.target s)) T

/-- Distinguished operator pairs in two copies of the tensor product. -/
def actions {T : Word} (p : Active T) (i : ι) :
    Mor (copies Bool (K.obj T)) (copies Bool (K.obj T)) :=
  bipro.map (fun s => (K.seat (p s)).insert (op s i))

end Kit

variable [Measured A] {X : A}

/-- Length defect under an operator. -/
def defect (U : Sb X) (f : Mor X X) : ℝ :=
  (len A).sb (U ⊔ f.push U) - (len A).sb U

abbrev Twin (X : A) := Sb (copies Bool X)

def project (J : Twin X) (s : Bool) : Sb X := (bipro.proj _ s).push J
def single (J : Twin X) (s : Bool) : Sb X := (bipro.incl _ s).pull J

/-- Near-isomorphism. The first two lengths are projection kernel
and cokernel lengths. -/
def Full (J : Twin X) (r : ℝ) : Prop :=
  ∀ s,
    (len A).sb J - (len A).sb (project J s) ≤ r ∧
    len A X - (len A).sb (project J s) ≤ r

namespace Kit

open CategoryTheory.Langlands

variable [Tensor A] [TensorExact A]
  {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)} (K : Kit op) {T : Word}

/-- The generators. Permutations only among slots of same label;
we don't need permutations among seed slots. Seed cuts are
inserted at one slot at a time. -/
structure Allows (S : Syntax (K.obj T)) : Prop where
  target (s) (e : Emb (.leaf (.target s)) T) (i) :
    S.writes ((K.seat e).insert (op s i))
  unit {I : Type} [Finite I] (e : Emb (.leaf (.scalar I)) T) (i j : I) :
    S.writes ((K.seat e).insert (bipro.proj _ i ≫ₐ bipro.incl (fun _ => tUnit A) j))
  perm (g : Iso T T) :
    (∀ i, T.lab i = Label.seed → g i = i) →
    S.writes (g.coh K.label).hom
  seed (e : Emb (.leaf Label.seed) T) (i) :
    S.reads (((K.seat e).array K.I).sub (K.flag.ge i))

def Can {I : Type} [Finite I] (U : Sb (copies I (K.obj T))) : Prop :=
  ∀ (S : Syntax (K.obj T)), K.Allows S → S.reads U

def UsesSeed (T : Word) : Prop := Nonempty (Emb (.leaf Label.seed) T)

/-- Exchange in a tensor product, with PP definability. -/
def Exchange (ε : ℝ) : Prop :=
  ∃ T : Word, UsesSeed T ∧ 0 < len A (K.obj T) ∧
    ∃ (p : Active T) (J : Twin (K.obj T)),
      K.Can J ∧
      Full J (ε * len A (K.obj T)) ∧
      ∀ i, defect J (K.actions p i) ≤ ε * len A (K.obj T)

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
