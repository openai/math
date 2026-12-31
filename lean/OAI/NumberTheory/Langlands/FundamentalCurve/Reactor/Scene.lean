module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps

/-!
Split chart and its filtered background.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle
open scoped Matrix.Norms.Elementwise

structure Plate where
  obj : Type
  [lat : CompleteLattice obj]
  [rk : Ranked obj]
  [ok : CutOK obj]
  c : Chart obj (Fin 2)

attribute [instance] Plate.lat Plate.rk Plate.ok

/-- Constructor spelling out the lattice. -/
abbrev Plate.of (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] (c : Chart L (Fin 2)) :
    Plate := ⟨L, c⟩

/-- Embed the first plate as an initial interval of the second. -/
structure Emb (P Q : Plate) (f : P.obj → Q.obj) : Prop where
  mono : Monotone f
  rank : ∀ x, rk (f x) = rk x
  inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y
  onto : ∀ y ≤ f ⊤, ∃ x, f x = y
  reg : ∀ x, Q.c.reg (f x) ↔ P.c.reg x
  degree : ∀ x, P.c.reg x → Q.c.deg (f x) = P.c.deg x

/-- X and Z embedded in the ambient L, and a regular grade F of Z. -/
structure Scene where
  X : Plate
  Z : Plate
  L : Plate
  iX : X.obj → L.obj
  iZ : Z.obj → L.obj
  n : ℕ
  F : FlagChain Z.obj n
  regular : Z.c.IsGrade F

namespace Scene

variable (s : Scene)

abbrev x : s.L.obj := s.iX ⊤
abbrev z : s.L.obj := s.iZ ⊤

/-- Lattice of the associated graded of Z. -/
abbrev graded := ∀ a, s.F.Cell a

abbrev chart : Chart s.graded (Fin 2) := s.Z.c.grade s.F s.regular

def gr (u : s.Z.obj) : s.graded :=
  fun a => RankIcc.cut (s.F.le a) u

/-- Valid splitting and grading. -/
structure Valid : Prop where
  embX : Emb s.X s.L s.iX
  embZ : Emb s.Z s.L s.iZ
  inf : s.x ⊓ s.z = ⊥
  sup : s.x ⊔ s.z = ⊤
  strict : s.L.c.deg ⊤ = s.X.c.deg ⊤ + s.Z.c.deg ⊤
  grade_size : 0 < s.n

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
