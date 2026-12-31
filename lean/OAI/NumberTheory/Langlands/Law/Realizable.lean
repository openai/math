module

public import OAI.NumberTheory.Langlands.Law.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Realizable laws and compatible laws

We give a finite-approximation definition of the set of realizable laws.
This makes it definitionally the preimage of a closed set under a continuous
linear map and cuts some dependencies on step APIs.
Later we prove equivalence to realization in a step. See Paper 4. For this equivalence the assumptions `TensorMeasured` should
be imposed on the coefficient category; we omit this typeclass below since
the definition doesn't need to mention it.

We approximate diagrams using *bipartite* charts: each vertex has tail
and head representatives, and arrows are only interpreted tail-to-head,
with composition asserted through ranks. This way a strict chart can be
made even when arrows in a Serre quotient lift only as roofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

variable {A B C D : Ac.{0}}

/-- A raw bipartite assignment. -/
structure BiChart (C B : Ac.{0}) where
  tail : C → B
  head : C → B
  arr : ∀ {X Y}, Mor X Y → Mor (tail X) (head Y)

namespace BiChart

def ofAF (F : AF C B) : BiChart C B := ⟨F.obj, F.obj, F.map⟩

def pull (P : BiChart C B) (F : AF D C) : BiChart D B :=
  ⟨fun X => P.tail (F X), fun X => P.head (F X), fun f => P.arr (F.map f)⟩

def fmt (P : BiChart C B) {ι : Type} (p : Fmt C ι) : Fmt B ι :=
  ⟨P.tail p.src, P.head p.tgt, fun i => P.arr (p.arr i)⟩

end BiChart

/-- Index for finite checks. -/
inductive Check (C A : Ac.{0})
| tail (X : C)
| head (X : C)
| identity (X : C)
| add {X Y : C} (f g : Mor X Y)
| comp {X Y Z : C} (f : Mor X Y) (g : Mor Y Z)
| test (t : Test C A)

open scoped Ac

def BiChart.eval [Abel B] [Tensor B] [Measured B]
    (P : BiChart C B) (j : AF A B) : Check C A → ℝ
  | .tail X => len B (P.tail X)
  | .head X => len B (P.head X)
  | .identity X => (len B).rk (P.arr (aid X))
  | .add f g => (len B).rk (P.arr (f+g) - (P.arr f + P.arr g))
  | @Check.comp _ _ _ Y _ f g => (len B).rk (bip.desc
       (bip.lift (P.arr (aid Y)) (P.arr g))
       (bip.lift (P.arr f) (P.arr (f ≫ₐ g))))
  | .test t => (len B).rk (Fmt.pair (tensorBi B) (P.fmt t.left) (t.right.map j))

variable [Tensor A]

/-- Desired outcomes of checks. -/
def TLaw.target (L : TLaw C A) : Check C A → ℝ
  | .tail X => L.mass X
  | .head X => L.mass X
  | .identity X => L.mass X
  | .add _ _ => 0
  | @Check.comp _ _ _ Y _ _ _ => L.mass Y
  | .test t => L t

variable [Abel A] [Measured A]

/-- A law realizable (to arbitrary accuracy on finite checks). -/
def Realizable (L : TLaw C A) : Prop :=
  L.target ∈ closure (Set.range (fun P : BiChart C A => P.eval (AF.id A)))

/-- A compatible law is realizable and satisfies the coefficient equation.

Compatibility of an actual diagram in a step is stronger: it additionally
requires descent. Thus this terminology at the *law* level is merited once
we have the mixing theorem (paper's seed hypothesis, etc), supplying a
descended realization for each realizable law. -/
structure Compatible (S : ActionA C A) (L : TLaw C A) : Prop where
  realizable : Realizable L
  balanced : IsBalanced S L

end OAI.NumberTheory.Langlands.Law
