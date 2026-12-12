module

public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Coprod
public import OAI.NumberTheory.Transcendence.Lefschetz.An

/-! Analytification preserves finite coproducts. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {ι : Type*} [Finite ι] (A : ι → SFT S) (s : S.pt ℂ)

def sigmaPtHomeo : (Σ i, (A i).pt s) ≃ₜ (∐ A).pt s := by
  have h : Function.Bijective (fun x : Σ i, (A i).pt s => (Sigma.ι A x.1).pt x.2) := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      change (Sigma.ι A i).pt x = (Sigma.ι A j).pt y at h
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.mp (disjoint_range_sigmaι A hij)
          (((Sigma.ι A i).mem_range_analytic_pt _).mp ⟨x,rfl⟩)
          (((Sigma.ι A j).mem_range_analytic_pt _).mp ⟨y,h.symm⟩)
      exact congrArg _ (((Sigma.ι A i).isOpenEmbedding_pt s).injective h)
    · intro x
      obtain ⟨i,y,hy⟩ := exists_sigmaι A x.val.support
      obtain ⟨z,hz⟩ := ((Sigma.ι A i).mem_range_analytic_pt x).mpr ⟨y,hy⟩
      exact ⟨⟨i,z⟩, hz⟩
  refine (Equiv.ofBijective _ h).toHomeomorphOfContinuousOpen ?_ ?_
  · exact continuous_sigma_iff.mpr fun i => (Sigma.ι A i).continuous_pt s
  · exact isOpenMap_sigma.mpr fun i => ((Sigma.ι A i).isOpenEmbedding_pt s).isOpenMap

@[simp] theorem sigmaPtHomeo_apply (i : ι) (x : (A i).pt s) :
    sigmaPtHomeo A s ⟨i,x⟩ = (Sigma.ι A i).pt x := rfl

instance : PreservesFiniteCoproducts (anFunctor s) := by
  refine ⟨fun n => ⟨fun {F} => ?_⟩⟩
  let B := F.obj ∘ Discrete.mk
  let D := fun i => (anFunctor s).obj (B i)
  let v : TopCat.of ((i : Fin n) × (D i : Type)) ≅ (anFunctor s).obj (∐ B) :=
    TopCat.isoOfHomeo (sigmaPtHomeo B s)
  let e := TopCat.sigmaIsoSigma D ≪≫ v
  have h : sigmaComparison (anFunctor s) B = e.hom := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison]
    exact (TopCat.sigmaIsoSigma_hom_ι_assoc D i v.hom).symm
  have : IsIso (sigmaComparison (anFunctor s) B) := by rw [h]; infer_instance
  have := PreservesCoproduct.of_iso_comparison (anFunctor s) B
  exact preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm

end AlgebraicGeometry.SFT
