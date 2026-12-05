module

public import OAI.Yamabe.Continuation.BundleComparison
public import OAI.Yamabe.Continuation.OrbitVanishing
public import OAI.Yamabe.Continuation.SphereKernel

namespace OAI

open Set TopologicalSpace
open scoped ContinuousMap

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology.Principal

/-- AS evenness of a classifying space from comparison to the based mapping group. -/
public theorem even
    (loop : ∀ (A : Type) [TopologicalSpace A] [Group A] [IsTopologicalGroup A],
      Nonempty (A ≃ₜ sphereEucl 3) → Acyclic (pathComponent (1 : Loop (Loop (Loop A)))))
    {H Configuration B M G : Type} [TopologicalSpace H] [Group H]
    [TopologicalSpace Configuration] [TopologicalSpace B] [TopologicalSpace M]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MetrizableSpace Configuration] [MetrizableSpace B] [MetrizableSpace G]
    [ContractibleSpace Configuration]
    (P : Principal H Configuration B) (b : M) (sphere : Nonempty (M ≃ₜ sphereEucl 4))
    (cover : SphericalCover G)
    (model : ∃ p : H →ₜ* G, HasLocalSections p ∧
      ∃ i : p.ker →ₜ* BasedMap b G, ∃ e : p.ker ≃ₕ BasedMap b G, ∀ x, e x = i x) :
    OddVanishes B := by

  obtain ⟨p,hp,i,e,he⟩ := model
  have orb : Orbit.AlmostFreeQuotient G (P.project p) := {
    quotient := Sections.quotient (P.project_split p) (P.project_cont p)
    rel := P.associatedBundle_orbit p
    finite a := (finite_singleton 1).subset fun _ h =>
      P.associatedBundle_free p a (h.trans (one_smul _ a).symm)
  }
  apply orb.even cover
  apply Acyclic.even
  obtain ⟨E,Y,_,_,_,_,_,_,_,_,q,hq,⟨f⟩,_,_,hy⟩ :=
    BasedMap.model Acyclic acyclic_unit acyclic_prod loop b sphere cover
  let j : p.ker →ₜ* E := {
    toFun := fun x => f (i x)
    continuous_toFun := continuous_subtype_val.comp (f.continuous.comp i.continuous)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' x y := by rw [map_mul, map_mul]; rfl
  }
  exact (P.kernel p hp).acyclic_via_model j q
    (fun x => (f (i x)).property) hq hy
    (e.trans f.toHomeomorph.toHomotopyEquiv)
    (fun x => congrArg (fun z => (f z).val) (he x))

end Yamabe.Continuation.RationalCohomology.Principal

end OAI
