module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBinary
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmIsolate
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSliceDimension
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBoxTrace
import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit

/-!
# Products and traces: assembly

* **Mult, Trace, Product**: API and assembly node.
* **Binary**: binary products. For factor existence: averaging rigidity,
  minimal-dimension argument, spanning.
* **Isolate**: spectral isolation and detection. Uses Extract, realizing
  matrix units by simultaneous density.
* **SliceDimension**: restricted-product slices. Varying one coordinate
  using partial trace, then minimizing, yields eventual local multiplicity
  one and global pure vectors.
* **BoxTrace**: factorization of coset traces and applications, again by
  varying one coordinate.
* Here: existence of local and away factors using the binary results;
  proof of ProductTheory.
-/

namespace Rep.ProductPf

open OAI.NumberTheory.Transcendence.Modularity

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {K U : ∀ i, Subgroup (G i)}
  {π : Rep.{0} ℂ (R.RP K)} {σ : ∀ i, Rep.{0} ℂ (G i)}
variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
variable [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]

theorem hasFactor_single (hp : π.IsAI) (hK : ∀ i, (K i).IsCO) (i : ι) :
    π.HasFactor (R.single K i) (π.factor (R.single K i)) := by
  have := openFact hK
  have := R.loc_compact K hK
  let f : R.away K {i} × G i →* R.RP K := (R.splitOne K i).symm.toMulEquiv
  have hp' : (π.pull f).IsAI := hp.pullEquiv (R.splitOne K i).symm
  have he : R.single K i = f.comp (MonoidHom.inr _ _) := MonoidHom.ext fun g => by
    change _ = (R.splitOne K i).symm (1,g)
    simp [R.splitOne_symm]
  rw [he]
  exact hasFactor_factor ⟨_,(hasFactor_comp_iff ..).mpr (hasFactor_inr hp')⟩

theorem hasFactor_away (hp : π.IsAI) (hK : ∀ i, (K i).IsCO) (S : Finset ι) :
    π.HasFactor (R.away K S).subtype (π.factor (R.away K S).subtype) := by
  have := openFact hK
  have := R.loc_compact K hK
  let f : R.away K S × ((i : S) → G i) →* R.RP K := (R.splitFinite K S).symm.toMulEquiv
  have hp' : (π.pull f).IsAI := hp.pullEquiv (R.splitFinite K S).symm
  have he : (R.away K S).subtype = f.comp (MonoidHom.inl _ _) := MonoidHom.ext fun g => by
    change g.val = (R.splitFinite K S).symm (g,1)
    simp [R.splitFinite_symm]
  rw [he]
  exact hasFactor_factor ⟨_,(hasFactor_comp_iff ..).mpr (hasFactor_inl hp')⟩

theorem hasFactor_prAway_single {S : Set ι} {τ : Rep.{0} ℂ (R.away K S)}
    (hp : τ.IsAI) (hK : ∀ i, (K i).IsCO) (i : ι) :
    τ.HasFactor ((R.prAway K S).comp (R.single K i))
      (τ.factor ((R.prAway K S).comp (R.single K i))) := by
  have := openFact hK
  have hp' := hp.pull (R.continuous_prAway K S) (R.open_prAway K S)
    (fun x => ⟨_,R.prAway_val K S x⟩)
  exact hasFactor_factor ⟨_,(hasFactor_comp_iff ..).mpr (hasFactor_single hp' hK i)⟩

end Rep.ProductPf

namespace OAI.NumberTheory.Transcendence.Modularity

open Rep

public theorem ProductTheory.assemblyStep : ProductTheory where
  isEquiv_of_cosetTrace hp hps ht hts h := ProductPf.isEquiv_of_cosetTrace hp hps ht hts h
  isolate hp hps hs hss ht hn _ _ hK hK' a a' h :=
    ProductPf.isolate hp hps hs hss ht hn hK hK' a a' h
  mult_adm hp hs := ProductPf.mult_adm hp hs
  mult_ss hp hps hs := ProductPf.mult_ss hp hps hs
  hasFactor_inl hp := ProductPf.hasFactor_inl hp
  hasFactor_inr hp := ProductPf.hasFactor_inr hp
  hasFactor_inl_iff hp hs := ProductPf.hasFactor_inl_iff hp hs
  hasFactor_mult hp hs := ProductPf.hasFactor_mult hp hs
  hasFactor_single hp hK i := ProductPf.hasFactor_single hp hK i
  hasFactor_away hp hK S := ProductPf.hasFactor_away hp hK S
  hasFactor_prAway_single hp hK i := ProductPf.hasFactor_prAway_single hp hK i
  eventually_spherical_line hp hK _ hf := ProductPf.eventually_spherical_line hp hK hf
  slice_dim hp hK _ hf _ hc he := ProductPf.slice_dim hp hK hf ⟨hc,he⟩
  exists_pure hp hK _ hf _ hu he := ProductPf.exists_pure hp hK hf hu he
  finrank_fixed_box hp hK _ hf _ hu he := ProductPf.finrank_fixed_box hp hK hf hu he
  fixed_box_ne_bot hp hK _ hf _ hu he := ProductPf.fixed_box_ne_bot hp hK hf hu he
  cosetTrace_box hp hK _ hf _ hu he g := ProductPf.cosetTrace_box hp hK hf hu he g
  isEquiv_of_single hp hK _ hf _ ht hf' := ProductPf.isEquiv_of_single hp hK hf ht hf'
  cosetTrace_pi hp _ hf _ hu g := ProductPf.cosetTrace_pi hp hf hu g

end OAI.NumberTheory.Transcendence.Modularity
