module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.AG.Effective
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! # The locus off the origin -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Space

namespace Ground
variable (G : Ground)

def coordinate : (QC.unit G.line).Sec :=
  ⟨fun x => core.proj G.p _ x, by
    rintro A B x _ f rfl
    exact congrArg (fun g => g.hom x) (core.map_proj G.p f).symm⟩

lemma range_origin : Set.range (ptMap G.origin) = G.coordinate.zeroSet := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    cases p with
    | point A y q =>
      rw [ptMap_point]
      exact G.coordinate.mem_zeroSet (map_zero (core.proj G.p A).hom) q
  · rintro _ ⟨p,rfl⟩
    cases p with
    | point A y q =>
      obtain ⟨B, _, f, hf⟩ := exists_perfect_homeomorph G.p A
      obtain ⟨q,rfl⟩ := hf.surjective q
      rw [← point_map]
      let x := G.coordinate.zeros.space.map f y
      refine ⟨point PUnit.unit q, ?_⟩
      suffices (0 : G.Coord B) = x.val from congrArg (fun y => point (X:=G.line) y q) this
      exact (ConcreteCategory.bijective_of_isIso (core.proj G.p B)).injective
        ((map_zero (core.proj G.p B).hom).trans x.property.symm)

lemma generic_eq : G.generic = G.coordinate.zeroSetᶜ := by
  rw [generic, range_origin]

end Ground

variable {R : Roster} {S : Shape R}

lemma Layer.generic_eq (O : Layer S) (T : Trait S) :
    O.generic = (O.param T).sec.zeroSetᶜ := by
  rw [Layer.generic, Ground.generic_eq, Set.preimage_compl, ← QC.Sec.zeroSet_pull]
  rfl

lemma Model.generic_eq {O : Layer S} {T : Trait S} (M : Model O T) :
    M.generic = M.param.sec.zeroSetᶜ := by
  rw [Model.generic,O.generic_eq T, Set.preimage_compl, ← QC.Sec.zeroSet_pull]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
