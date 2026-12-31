module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Rewinding by the canonical Apron step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


section apron

variable {N : Ac.{0}} [Tensor N]

private theorem fit_step (p : Apron N) (x a) :
    (p.fit x).hom ▷ₐ a ≫ₐ (p.step x a).hom =
      (tAssoc ..).hom ≫ₐ (p.fit _).hom := by
  change _ ≫ₐ ((p.fit x).inv ▷ₐ a ≫ₐ _) ≫ₐ _ = _
  simp [← Mor.seq_assoc, ← wr_seq]

private theorem incl_step {ι : Type} [Finite ι] (p : ι → Apron N) (x a) (j) :
    bipro.incl (fun i => (p i).plug x) j ▷ₐ a ≫ₐ ((Apron.sum p).step x a).hom =
      ((p j).step x a).hom ≫ₐ bipro.incl (fun i => (p i).plug (x ⊗ₒ a)) j := by
  apply (show Mor.IsIso (((p j).fit x).hom ▷ₐ a) from
    ((tRight a).iso ((p j).fit x)).hom_isIso).cancel_left.mp
  rw [← Mor.seq_assoc, ← wr_seq, ← Apron.incl_fit_sum, wr_seq, Mor.seq_assoc, fit_step]
  rw [← Mor.seq_assoc (((p j).fit x).hom ▷ₐ a), fit_step, Mor.seq_assoc,
    ← Apron.incl_fit_sum]
  strings

/-- Pull out a seed spectator. -/
def Rollout.sling (s x a y : N) :
    IsoA ((s ⊗ₒ x ⊗ₒ a) ⊗ₒ y) (((s ⊗ₒ x) ⊗ₒ y) ⊗ₒ a) :=
  (((IsoA.refl s).tensor (.refl _)).tensor (.refl y)).trans <|
    ((tAssoc ..).symm.tensor (.refl y)).trans <|
      (tAssoc ..).trans <|
        ((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm

private theorem step_sling (s x a y z : N) :
    ((((Apron.left s).extend y).extend z).step x a).hom =
      (tAssoc _ z a).hom ≫ₐ _ ◁ₐ (tBraid z a).hom ≫ₐ (tAssoc ..).inv ≫ₐ
        (Rollout.sling s x a y).inv ▷ₐ z := by
  dsimp only [Rollout.sling, Apron.step, Apron.cut, Apron.extend, Apron.left,
    tLeft, tRight, AF.iso]
  strings

end apron

namespace Rollout

variable (M) (i : I) (s : Pkt (M.N i) Grade)

theorem into_step (x a p j) :
    M.into i (pkg M i s x p) j ▷ₐ a ≫ₐ (step M i s x a p).hom =
      M.turn i a ((pkg M i s x p).term j) ((pkg M i s (Column.plus x a) p).term j) rfl
        (sling (s.term j.1.1).aux x.aux a (p.term j.2).aux).symm ≫ₐ
          M.into i (pkg M i s (Column.plus x a) p) j := by
  refine (incl_step (fun k : Pos M i s p =>
    ((Apron.left (s.term k.1.1).aux).extend (p.term k.2).aux).extend
      (last M i s x.g p k)) x.aux a j).trans (congrArg (· ≫ₐ _) ?_)
  exact (step_sling ..).trans (by simp [Machine.turn]; rfl)

theorem rewinds_step (x a p) :
    M.Rewinds i (pkg M i s x p) (pkg M i s (Column.plus x a) p) a
      (step M i s x a p).hom :=
  ⟨Equiv.refl _, fun _ => ⟨rfl, _, into_step ..⟩⟩

end Rollout
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
