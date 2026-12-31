module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Constraint edges in rollout -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
namespace Apron

open CategoryTheory.Langlands

variable {N C : Ac} [Tensor N] {P : Apron N} {F : AF N C} {A : Active F}
  {x a b : N}

lemma Sees.last {g} (h : P.Sees A (F.map (tRUnit x).hom) g) :
    F.map (P.step x (tUnit _)).hom ≫ₐ g = F.map (tRUnit (P.plug x)).hom := by
  simpa using (Sees.exit (P := P) (f := aid _) (A := A) (g := g) (by simpa)).symm

private lemma endCut (x a : N) :
    (P.step x a).hom = (P.fit x).inv ▷ₐ a ≫ₐ (tAssoc ..).hom ≫ₐ (P.fit _).hom :=
  Mor.seq_assoc ..

lemma Sees.joinEnd {g} (h : P.Sees A (F.map (tAssoc x a b).hom) g) :
    F.map ((P.step x a).hom ▷ₐ b) ≫ₐ F.map (P.step (x ⊗ₒ a) b).hom ≫ₐ g =
      F.map (tAssoc ..).hom ≫ₐ F.map (P.step x (a ⊗ₒ b)).hom := by
  unfold Sees at h
  rw [endCut (x ⊗ₒ a) b, AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,
    ← h,Active.wl_passive]
  simp only [← F.map_seq]
  rw [← raₐ% wr_seq, endCut,endCut, Mor.seq_assoc,Mor.seq_assoc,
    IsoA.hom_inv,Mor.seq_aid,raₐ% wr_seq,raₐ% tPentagon,raₐ% tAssoc_nat₁]

end Apron

namespace PIT.Rollout
open Supply

variable {I : Type} [Tools] (M : Machine I) (i : I) (s : Pkt (M.N i) Grade)

local notation "B" => M.bench i

lemma lastStep (x : Atom (M.N i) Grade) (p) :
    (B).F.map (step M i s x (tUnit _) p).hom ≫ₐ
      edge M i s (add M i x.g ((B).F.map (tRUnit x.aux).hom)) p =
      (B).F.map (tRUnit _).hom :=
  (sees_add M i s x.g p ((B).F.map (tRUnit x.aux).hom)).last

lemma joinStep (x : Atom (M.N i) Grade) (a b p) :
    (B).F.map ((step M i s x a p).hom ▷ₐ b) ≫ₐ
      (B).F.map (step M i s (Column.plus x a) b p).hom ≫ₐ
      edge M i s (add M i x.g ((B).F.map (tAssoc x.aux a b).hom)) p =
      (B).F.map (tAssoc ..).hom ≫ₐ (B).F.map (step M i s x (a ⊗ₒ b) p).hom :=
  (sees_add M i s x.g p ((B).F.map (tAssoc x.aux a b).hom)).joinEnd

end PIT.Rollout
end OAI.NumberTheory.Langlands.LatticeModifications
