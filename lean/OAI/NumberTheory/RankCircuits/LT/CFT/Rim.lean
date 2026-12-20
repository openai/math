module

public import OAI.NumberTheory.RankCircuits.LT.Base.Degree
public import OAI.NumberTheory.RankCircuits.XL.Seed.Nest

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]

lemma allComplex_iff_tc :
    AllComplex K ↔ IsTotallyComplex K :=
  allComplex_iff.trans dark.symm

namespace Spot

private lemma rim_fiber (a b : Emb K) :
    InfinitePlace.mk a.air = InfinitePlace.mk b.air ↔ of none a = of none b := by
  rw [InfinitePlace.mk_eq_iff, ← Emb.air_conj,
    Emb.air.injective.eq_iff, Emb.air.injective.eq_iff, of_eq]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨Complex.conjAe, rfl⟩
  · rintro ⟨g,rfl⟩
    rcases galAir_arch g with rfl|rfl
    · left; simp
    · exact .inr rfl

def rim (v : Spot K none) : Rim K := InfinitePlace.mk v.rep.air

lemma rim_of (a : Emb K) :
    (of none a).rim = InfinitePlace.mk a.air :=
  (rim_fiber ..).mpr (of_rep _)

lemma rim_bijective :
    Function.Bijective (rim (K := K)) := by
  constructor
  · intro v w h
    simpa using (rim_fiber ..).mp h
  · intro v
    obtain ⟨a,e⟩ := Emb.air.surjective v.embedding
    exact ⟨of none a, by rw [rim_of,e,InfinitePlace.mk_embedding]⟩

lemma rim_under (v : Spot K none) (g : Deck K) :
    (v.under (g : K →+* K)).rim = rims g⁻¹ v.rim := by
  obtain ⟨a,rfl⟩ := of_surjective v
  rw [under_of,rim_of,rim_of]
  rfl
