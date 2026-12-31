module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Equivariant.Spark

/-!
# # Starting from horizontal lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Lab

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} {d : Dial S σ}
  {O : Layer S}

private lemma basic_iso (A : Ordnance S) (O : Layer S) :
    IsIso (A.trivial O).special.map := by
  refine (Space.isIso_iff_bijective _).mpr (fun B => ⟨fun x y e => ?_, fun y => ?_⟩)
  · exact Subtype.ext (Prod.ext (x.2.trans ((congrArg O.spIncl.app e).trans y.2.symm)) e)
  · exact ⟨⟨(O.spIncl.app y, y), rfl⟩, rfl⟩

private lemma root_positive (A : Ordnance S) (g : O.Gilded) {w} (v : S.ValidWidth w) :
    (A.trivial O).special.hrz w ∈ (A.trivial O).special.gd.positive := by
  let X := (A.trivial O).special
  let f : Special.Map (.refl O) X O.land := ⟨X.map,rfl,X.equivariant⟩
  have := basic_iso A O
  rw [← f.pull_hrz (by exact_mod_cast g.pos)]
  exact X.equivariant.positive_iso (g.price v)

lemma chamber_gate (b : A.Body) (v : d.Valid) (h : A.Holds O) (g : O.Gilded) :
    ∃ (X : A.Cell O) (L : ELine X.farm.special.gd),
      EPicR.cls L ∈ X.farm.special.gd.positive ∧
      EPicR.cls L ∈ ((A.chamber d).q X).L.range := by
  obtain ⟨z,vz,w,hw⟩ := v.reaches
  let X := b.basic h
  refine ⟨X,positive_integral ?_ (X.farm.special.rational_hrz z (b.pos X))
    (root_positive A g vz)⟩
  exact ⟨w,congrArg X.farm.special.hrz hw⟩

end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
