module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {e : ActionA (F.V L m) A} {b : q.Cue e}


/-- Liveness and edge accompaniment. -/
structure Waltz (b : q.Cue e) : Prop extends Plays b where
  live (x) : ∀ᶠ p in F.studio.test.high, F.roll.live x p
  spin {x y} (f : F.seeds.edge x y) (a) :
    e.map (F.line L m f) (aid (q.c.via a)) ≫ₐ (b.sit y a).hom =
      (b.sit x a).hom ≫ₐ F.line L m (op.carriage.edge f a)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
