module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeClassical
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite

/-!
# Extracting classicality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular Filter
open scoped MatrixGroups

namespace Classicality

set_option backward.isDefEq.respectTransparency false in
theorem Extraction.assemblyStep [Packets] (h : Weight.Extraction) : Extraction where
  cusp {t d N} _ f hf hr := by
    let a : ℕ → ℂ := fun n => if h : n.Prime then t ⟨n,h⟩ else 0
    let b : ℕ → ℂ := fun n => if h : n.Prime then n * d ⟨n,h⟩ else 0
    have hp : Weight.GoodEigen a b (coeff f) := by
      obtain ⟨s,hs,he⟩ := mem_comap.mp (comap_cofinite_le (fun p : Nat.Primes => p.val) hr)
      rw [Weight.GoodEigen, ← Nat.cofinite_eq_atTop]
      filter_upwards [hs] with p hp hq n
      unfold a b
      rw [eq_sub_iff_add_eq, dite_eq_left hq, dite_eq_left hq]
      exact (he (a := ⟨p,hq⟩) hp n).symm
    obtain ⟨g,_,hg⟩ := h 0 N f hf a b hp
    refine ⟨g,?_⟩
    have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
      Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
    filter_upwards [ht.eventually hg] with p e
    simpa [a, b, p.property, Weight.neb, p.property.ne_zero] using e p.property
  twist f χ := by
    obtain ⟨μ,c,r,u⟩ := Ifd.exists_dirichlet χ
    obtain ⟨g,_,_,e⟩ := f.exists_twist μ c r
    refine ⟨g, ?_⟩
    filter_upwards [u,e] with p hp he
    simpa [hp, Weight.Newform.T, Weight.Newform.S] using he

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
