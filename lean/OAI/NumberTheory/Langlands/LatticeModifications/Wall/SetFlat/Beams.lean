module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Page
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

open Langlands

open Limits

lemma poPerfect {G : Ground} {A B C : G.Alg}
    [PerfectRing A G.p] [PerfectRing B G.p] [PerfectRing C G.p]
    (f : A ⟶ B) (g : A ⟶ C) :
    PerfectRing (pushout f g : G.Alg) G.p := by
  have := (isPerfect_spec G.p A).mpr (by infer_instance)
  have := (isPerfect_spec G.p B).mpr (by infer_instance)
  have := (isPerfect_spec G.p C).mpr (by infer_instance)
  exact (isPerfect_spec ..).mp ((IsPushout.of_hasPushout f g).spec.isPerfect G.p)

variable (b : SetFlat S)

lemma pull [PerfectRing A R.p] (x : S.atlas ⊤ A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (g : A ⟶ B) (f : b.H ⟶ B),
      g.hom.toRingHom.Flat ∧ Function.Surjective (primeMap g) ∧
      (S.atlas ⊤).map g x = (S.atlas ⊤).map f b.x := by
  obtain ⟨_,_,_,f,v,k,s,e⟩ := b.cover
  obtain ⟨g,rfl⟩ := (v _).2 x
  refine ⟨_,poPerfect f g,pushout.inr _ _,pushout.inl _ _,
    (IsPushout.of_hasPushout ..).ring_flat k,?_,?_⟩
  · intro p
    obtain ⟨q,h⟩ := s (primeMap g p)
    obtain ⟨t,-,a⟩ := (IsPushout.of_hasPushout ..).exists_prime h
    exact ⟨t,a⟩
  · rw [← e,← Space.map_comp,← Space.map_comp,pushout.condition]

lemma beam (P : Prism R.k) (x : Inspector S P.R) :
    ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (f : b.H ⟶ Q.R) (j : R.JAll),
      x.map φ = j • b.inspector.map f := by
  obtain ⟨B,_,g,f,-,s,e⟩ := b.pull x.x
  obtain ⟨p,-⟩ := s P.star
  obtain ⟨Q,ψ,-⟩ := Prism.of_prime p
  have eq : (x.map (g ≫ ψ)).x = (b.inspector.map (f ≫ ψ)).x := by
    rw [Inspector.map_x,Inspector.map_x,Space.map_comp,Space.map_comp,e]; rfl
  obtain ⟨j,k⟩ := Inspector.smul_field _ _ Q.isField eq.symm
  exact ⟨Q,_,_,_,k.symm⟩

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
