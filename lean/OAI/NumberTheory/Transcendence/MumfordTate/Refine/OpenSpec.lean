module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-! # Betti open-cover descent, ordered Čech -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Cube

variable {S : Scheme.{0}} {ι : Type}

/-- The intersection cube of an open cover. -/
def IsOpenCube (X : Cube ι ⥤ SFT S) : Prop :=
  IsCartesian X ∧
  (∀ i, IsOpenImmersion (leg X i).hom) ∧
  ∀ x, ∃ i, x ∈ Set.range (leg X i).hom

/-- Ordered Čech comparison. -/
class BettiOpen.{v,u} : Prop where
  qiso {K : Type} [Field K] (s : (Sp K).pt ℂ)
    {ι : Type} [LinearOrder ι] [Fintype ι]
    {J : Type u} [Category.{v} J]
    (F : J × Cube ι ⥤ SchFT K) (A : Cell J)
    (h : ∀ j : J, IsOpenCube (vertex F j))
    (T : Type) [AddCommGroup T] :
    (Cell.pull (Betti.via (SFT.anFunctor s) T) (punchAug F A)).Qiso

end OAI.NumberTheory.Transcendence.Cube
