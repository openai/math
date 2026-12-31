module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand

/-! Reading through pencils that illuminate every coordinate. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]

namespace Stand

variable {σ : Type}

/-- Directions nonnegative and touching all coordinates. -/
def Flood (s : Lab.Stencil σ F) : Prop :=
  (∀ i c, 0 ≤ s.dir i c) ∧ ∀ c, ∃ i, 0 < s.dir i c

variable [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

abbrev sweep (p : (test x U F m).Pencil d s) (D : Gleaner x U m) :
    Scanner (venue x U F m).C :=
  ⟨D.metal, σ → ℚ, fun i => see x U F m D (p.f.obj (Probe.bundle d i)), atTop⟩

abbrev beacon (p : (test x U F m).Pencil d s) (D : Gleaner x U m) :
    Scanner (venue x U F m).C :=
  ⟨D.metal, Probe.Line ℚ d, fun i => see x U F m D (p.f.obj i), atTop.map (Probe.bundle d)⟩

variable (x U F m)

structure Lit (D : Gleaner x U m) : Prop where
  draw : Nonempty (Draw x U F m D)
  scan {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F} (p : (test x U F m).Pencil d s) :
    Flood s → (sweep p D).Good
  line {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F} (p : (test x U F m).Pencil d s) :
    Flood s → (beacon p D).Good

end Stand

class LuminaLaw : Prop where
  glows {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]
    {p s} {D : Stand.Gleaner x U m} {r} : x.Grown U p s F m → D.Good r → Stand.Lit x U F m D

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
