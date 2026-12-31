module

public import OAI.NumberTheory.Langlands.Stored.Active
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
Any move is locally inner, by a scalar interoperating with passive
spectators.
-/

public section

namespace OAI.NumberTheory.Langlands.Stored

open CategoryTheory.Langlands

open scoped Ac

variable {K C : Ac} [Tensor K] {F : AF K C} {A : Active F}
  {S : Store} {r : S.Region} (D : Stored S A)

/-- An isomorphism implementing a move on arrows in the specified reserve,
coherent under left whiskering. -/
structure MatchMove (m : S.Move) (r : S.Region) where
  iso (X : K) : IsoA (F X) (F X)
  square {X Y : K} (f : Mor (F X) (F Y)) : D.Supports r f →
    f ≫ₐ (iso Y).hom = (iso X).hom ≫ₐ D.move m f
  wl (X Y) : A.wl X (iso Y).hom = (iso (X ⊗ₒ Y)).hom

theorem exists_matchMove (m : S.Move) (hr : S.Tiny r) :
    Nonempty (D.MatchMove m r) := by
  obtain ⟨k,_,_,_,he,hd⟩ := S.extend m hr
  obtain ⟨u,_,hu⟩ := D.inner (hr.sup (hr.act m)) hd
  let i (X : K) := (F.iso (tRUnit X)).symm.trans
    ((A.wlIso X u).trans (F.iso (tRUnit X)))
  have sq (X : K) : F.map (tRUnit X).hom ≫ₐ (i X).hom =
      A.wl X u.hom ≫ₐ F.map (tRUnit X).hom := by
    change _ ≫ₐ F.map (tRUnit X).inv ≫ₐ A.wl X u.hom ≫ₐ F.map (tRUnit X).hom = _
    rw [← Mor.seq_assoc,← F.map_seq,(tRUnit X).hom_inv,F.map_aid,Mor.aid_seq]
  refine ⟨i,?_,?_⟩
  · intro X Y f hf
    apply (F.map_isIso (tRUnit X).hom_isIso).cancel_left.mp
    rw [← hf he, ← raₐ% A.wr_unit, raₐ% sq, sq, raₐ% hu, A.wr_unit]
  · intro X Y
    apply (F.map_isIso (tRUnit (X ⊗ₒ Y)).hom_isIso).cancel_left.mp
    rw [sq, ← tAssoc_tRUnit, F.map_seq, Mor.seq_assoc, raₐ% A.wl_assoc]
    rw [← A.wl_passive, ← A.wl_seq, sq, A.wl_seq]

end OAI.NumberTheory.Langlands.Stored
