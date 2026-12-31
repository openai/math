module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Sealed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Packing a pair of singleton packets

At the joint sticker we will need the single packet on tensor of
batteries, whereas the punched era kernel is measured on the binary packet
tensor. We buy the same cut by an active matrix; we also track its
physical effect (passive!) through packing and the launch square.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise

open PIT
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

abbrev stage (α : Grade) (X : M.N i) :=
  (tBraid ((M.R i).v α) X).hom ≫ₐ M.into i (Pkt.atom α X) ()

/-- Canonical packet contraction, when grades add. -/
def knotMat {α β γ : Grade} {X Y Z : M.N i}
    (eq : α + β = γ) (q : IsoA (X ⊗ₒ Y) Z) :
    Mat (M.R i) (M.bench i).A ((Pkt.atom α X).mul (Pkt.atom β Y)) (Pkt.atom γ Z) :=
  fun _ _ => Ent.ofEq _ _ eq ((M.bench i).F.map q.hom)

theorem tie {α β γ : Grade} {X Y Z : M.N i}
    (eq : α + β = γ) (q : IsoA (X ⊗ₒ Y) Z) :
    let p := Pkt.atom α X
    let r := Pkt.atom β Y
    let t := Pkt.atom γ Z
    ∃ u : Mor (M.wire i (p.mul r)) (M.wire i t),
      u.IsIso ∧ M.fire i (knotMat M i eq q) = (M.bench i).F.map u ∧
      Pane (zip ((M.R i).mul eq) q.hom) (M.mult i p r ≫ₐ u)
        (stage M i α X) (stage M i β Y) (stage M i γ Z) := by
  subst γ
  intro p r t
  let w := (M.R i).v (α+β)
  have : Subsingleton (p.mul r).idx := inferInstanceAs (Subsingleton (Unit × Unit))
  have : Subsingleton t.idx := inferInstanceAs (Subsingleton Unit)
  refine ⟨M.off i (p.mul r) ((),()) ≫ₐ q.hom ▷ₐ w ≫ₐ M.into i t (), ?_, ?_, ?_⟩
  · exact (bipro.singleton _ _).hom_isIso.seq
      (((tRight w).iso q).hom_isIso.seq (bipro.singleton _ _).inv_isIso)
  · unfold Machine.fire knotMat
    let j : (p.mul r).idx := ((),())
    let k : t.idx := ()
    rw [Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ k, AF.map_seq, AF.map_seq]
    erw [Mat.at, Ent.eval, Ent.ofEq, Car.act_regrade, Car.act_pure, Active.wr_passive]
    rfl
  · have id : M.into i (p.mul r) ((),()) ≫ₐ M.off i (p.mul r) ((),()) = aid _ := by
      exact (bipro.singleton _ _).inv_hom
    unfold Pane stage zip
    rw [← tMap_seq_tMap, Mor.seq_assoc, Mor.seq_assoc,
      ← Mor.seq_assoc (M.into .. ⊗ₐ _) _, Machine.into_mult,
      Mor.seq_assoc (Graded.knot ..), ← Mor.seq_assoc (M.into ..), id, Mor.aid_seq]
    unfold Graded.knot tInterchange
    strings

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
