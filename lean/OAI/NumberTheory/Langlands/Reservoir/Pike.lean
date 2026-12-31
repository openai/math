module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open DG _root_.CategoryTheory
variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E]

local notation "S" => Eff U P w

lemma pike
    {F G : S ⟶ E} {f g : (S).Obj ⥤ E.Obj} {Q : Cuts E.triCat} {p : ℝ}
    (a : F.h ≅ f) (b : G.h ≅ g)
    (hf : Db.Sent Q p f)
    (hg : ∃ l r : ℝ, ∀ M, Q.Ioc l r (g.obj ((Db.up _).obj M)))
    (u : ∀ X, f.obj (full U P w X) ≅ g.obj (full U P w X))
    (n : ∀ X Y s, f.map (fullMap U P w X Y s) ≫ (u Y).hom =
      (u X).hom ≫ g.map (fullMap U P w X Y s)) :
    F = G ∧ ∃ v : f ≅ g, ∀ X, v.hom.app (full U P w X) = (u X).hom := by
  have h₁ : Db.Sent Q p F.h := fun M => ⟨Q.high_iso (hf M).1 (a.symm.app _), Q.low_iso (hf M).2 (a.symm.app _)⟩
  let j := fun X => (a.app _ ≪≫ u X ≪≫ b.symm.app _)

  have h₂ : Db.Sent Q p G.h := by
    obtain ⟨l, r, hr⟩ := hg
    intro M
    exact ⟨up_high G.exact ⟨l, fun N => Q.high_iso (hr N).1 (b.symm.app _)⟩
             (fun X => Q.high_iso (h₁ _).1 (j X)) M,
           up_low G.exact ⟨r, fun N => Q.low_iso (hr N).2 (b.symm.app _)⟩
             (fun X => Q.low_iso (h₁ _).2 (j X)) M⟩
  obtain ⟨e, v, hv⟩ := tip_pin h₁ h₂ j (by
    intro X Y s
    simp [j]
    rw [ ← Category.assoc (f.map _), n]
    simp)
  refine ⟨e, a.symm ≪≫ v ≪≫ b, fun X => ?_⟩
  simp [hv, j]

end OAI.NumberTheory.Langlands.Reservoir
