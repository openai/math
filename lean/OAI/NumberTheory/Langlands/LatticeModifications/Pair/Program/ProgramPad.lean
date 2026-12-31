module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ProgramLength
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Padding a program without changing the readout. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Abel S] [Tensor S]
  {R : Type*} [AddCommMonoid R] [PartialOrder R]
  {X Y a : S} (p : Program X)

public abbrev expand (B : S) : Program X where
  bat := B ⊗ₒ p.bat
  cut := (tAssoc _ _ _).hom.pull ((tLeft B).sub p.cut)

variable [TensorExact S] (l : Length S R)
  {B : S} (hb : ∀ A, l (B ⊗ₒ A) = l A)
include hb

public lemma expand_after (U : Sb (X ⊗ₒ a)) :
    l ((p.expand B).after U).quot = l (p.after U).quot := by
  let g := (tAssoc B p.bat X).hom ▷ₐ a ≫ₐ (tAssoc B p.wire a).hom
  have epi : g.Epic :=
    (((tRight a).iso _).hom_epic).seq (tAssoc _ _ _).hom_epic
  have pull : g.pull ((tLeft B).sub (p.after U)) = (p.expand B).after U := by
    rw [after, after, (tLeft_exact _).sub_sup, epi.pull_sup]
    dsimp only [g,expand]
    rw [left_pull, ← Mor.seq_pull, Mor.seq_assoc,tPentagon,
      Mor.seq_pull,assoc_sub_r,Mor.seq_pull,assoc_sub_m, right_pull]
  rw [← pull, quot_pull_epic _ epi,
    l.isIso ((tLeft_exact _).rightExact.quotComp_isIso _)]
  exact hb _


public lemma expand_read (q : Program Y) {C : S} (hc : ∀ A, l (C ⊗ₒ A) = l A)
    (U : Sb (X ⊗ₒ Y ⊗ₒ a)) :
    (p.expand B).read (q.expand C) l U = p.read q l U := by
  refine (p.expand_after l hb _).trans ?_
  change p.read (q.expand C) l U = _
  rw [read_swap p, read_swap p]
  exact q.expand_after l hc _

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
