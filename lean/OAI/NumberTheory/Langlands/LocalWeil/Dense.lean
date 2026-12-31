module

public import OAI.NumberTheory.Langlands.LocalWeil.Topology

import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-! Density and surjectivity. -/

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

theorem denseRange_toGalois : DenseRange (toGalois K) := by
  rcases LocalFld.dichotomy K with h | h
  · exact (surjective_toGalois_arch K).denseRange
  have hc : Continuous (AbsGal.degree K) := (AbsGal.degree K).continuous
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  have ho := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hc.isClosedMap.isQuotientMap hc (AbsGal.degree_surjective K))
  have hd : Dense (Set.range (fun n : ℤ => Multiplicative.ofAdd (n : ZHat))) :=
    ZHat.denseRange_intCast
  apply (hd.preimage ho.isOpenMap).mono
  rintro σ ⟨n, hn⟩
  obtain ⟨w, hw, -⟩ := exists_lift_na σ n (congrArg Multiplicative.toAdd hn.symm)
  exact ⟨w, hw⟩

theorem surjective_degree [IsUltrametricDist K] :
    Function.Surjective (degree K) := by
  intro n
  obtain ⟨σ, hσ⟩ := AbsGal.degree_surjective K (.ofAdd (n.toAdd : ZHat))
  obtain ⟨w, -, hw⟩ := exists_lift_na σ n.toAdd (congrArg Multiplicative.toAdd hσ)
  exact ⟨w, Multiplicative.toAdd.injective hw⟩

end OAI.NumberTheory.Langlands.LocalWeil
