module

public import OAI.NumberTheory.Langlands.Law.Binder

/-!
# Pivot theorem

A pivot is a vertex with two "legs" (arbitrary access arrows). Score
an intertwiner by the rank on that block. A PP bound uses any coefficient
object and PP condition to cut the block. Pivot theorem: simultaneously
achieve all PP bounds stably.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C A B : Ac.{0}}

structure Pivot (F G : AF C A) where
  x : C
  l : A
  r : A
  src : Mor l (F x)
  dst : Mor (G x) r

namespace Pivot

variable {F G : AF C A}

@[instance_reducible] def map (v : Pivot F G) (j : AF A B) :
    Pivot (F.seq j) (G.seq j) :=
  ⟨v.x,_,_,j.map v.src,j.map v.dst⟩

def block (v : Pivot F G) (t : AT F G) := v.src ≫ₐ t.app v.x ≫ₐ v.dst

variable [Abel A] [Measured A]

def points (t : AT F G) (v : Pivot F G) := (len A).rk (v.block t)

variable [Tensor A]

def expense (v : Pivot F G) {a : A} (V : Binder (packet v.x a)) :=
  (len A) ((v.src ▷ₐ a).pull (V.on F)).quot +
    (len A).sb ((v.dst ▷ₐ a).push (V.on G))

/-- All PP bounds are at least d. -/
def Low (v : Pivot F G) (d : ℝ) :=
  ∀ {a} (V : Binder (packet v.x a)), d * len A a ≤ v.expense V

/-- Hitting all PP bounds. -/
def Elite (p : Pivot F G → ℝ) :=
  ∀ v : Pivot F G, ∀ d, d ≤ p v ↔ v.Low d

variable [TensorMeasured A] [Serre.Available.{0}]

def fieldSet (F G : AF C A) : Set (Pivot F G → ℝ) :=
  {p | ∃ (I : Type) (U : UFrame I) (W : Step U A)
    (t : AT (F.seq (via U W)) (G.seq (via U W))),
    len _ W = 1 ∧ p = fun v => points t (v.map (via U W))}

class API : Prop where
  attain {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (hs : HasSeed A) (F G : AF C A) :
    ∃ p ∈ fieldSet F G, Elite p

end Pivot
end OAI.NumberTheory.Langlands.Law
