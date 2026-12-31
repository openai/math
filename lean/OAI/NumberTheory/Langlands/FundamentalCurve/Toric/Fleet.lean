module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS

/-!
# Sector fleets as booth inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}

/-- Sector list. -/
structure Fleet (rel : ι → ι → Prop) (A : Reg R) where
  atI : ι → BS A
  free i : (atI i).Free
  simple i : (atI i).Simple
  respects i j : rel i j → atI i = atI j

namespace Fleet

instance : CoeFun (Fleet rel A) (fun _ => ι → BS A) := ⟨atI⟩

lemma ext {X Y : Fleet rel A} (h : ∀ i, X i = Y i) : X = Y := by
  cases X; cases Y; congr; exact funext h

variable (X : Fleet rel A)

def raw (i : ι) := (X i).s

lemma allowed : Allowed rel A.b X.raw where
  free := X.free
  finite := X.simple
  respects i j h := congrArg BS.s (X.respects i j h)

structure Box (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  range i : (X i).s.InRange (-r) r
  center i : (X i).mean = 0

end Fleet

structure Device (R : Arith) [Coherent R] (rel : ι → ι → Prop) where
  b : Booth R ι
  law : b.Laws rel

namespace Device

variable (d : Device R rel)

@[implicit_reducible] def aux : Reg R := ⟨_, d.law.alive⟩

variable [NeutralTensor R]

def put (X : Fleet rel A) : BS (d.aux ⊗ᵣ A) :=
  ⟨d.b.put A.b X.raw, d.law.bounded A.alive X.allowed⟩
end Device
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
