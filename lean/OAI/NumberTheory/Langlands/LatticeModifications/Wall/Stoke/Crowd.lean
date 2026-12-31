module

public import Mathlib.Topology.Sober
public import Mathlib.Topology.NoetherianSpace

/-! # Finitely many lifts suffice -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
open Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]


lemma row [QuasiSober Y] (y : Y) :
    ∃ η ∈ genericPoints Y, η ⤳ y := by
  have h : y ∈ ⋃₀ irreducibleComponents Y := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨C,hC,hy⟩ := h
  let z := genericPoints.ofComponent ⟨C,hC⟩
  exact ⟨_,z.2,(genericPoints.isGenericPoint_ofComponent _).specializes hy⟩

lemma generic_eq [T0Space X] {x η : X} (h : x ∈ genericPoints X) (s : η ⤳ x) :
    η = x :=
  (s.antisymm (specializes_iff_mem_closure.mpr
    (h.2 isIrreducible_singleton.closure s.closure_subset (subset_closure rfl)))).eq

lemma crowd [T0Space X] [T0Space Y] [NoetherianSpace Y] [QuasiSober Y]
    {x : X} {f : Y → X} (hf : Continuous f) (ho : IsOpenMap f)
    {I : Type*} (s : I → Set Y) (cl : ∀ i, IsClosed (s i))
    (cov : ∀ y, f y = x → ∃ i, y ∈ s i) :
    ∃ J : Finset I, f ⁻¹' closure {x} ⊆ ⋃ i ∈ J, s i := by
  let B := f ⁻¹' closure {x}
  have cb : IsClosed B := isClosed_closure.preimage hf
  have := cb.isClosedEmbedding_subtypeVal.quasiSober
  let K := {w ∈ genericPoints B | f w = x}
  have : K.Finite := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset
    inter_subset_left
  choose g hg using (fun p : K => cov _ p.property.2)

  let := this.fintype
  obtain ⟨J,hJ⟩ := (finite_range g).exists_finset_coe
  refine ⟨J,?_⟩
  rw [ho.preimage_closure_eq_closure_preimage hf]
  refine closure_minimal ?_ (J.finite_toSet.isClosed_biUnion fun i _ => cl i)
  intro y (hy : f y = x)
  obtain ⟨p,hp,d⟩ := row (⟨y,subset_closure hy⟩ : B)
  have dy := d.map continuous_subtype_val
  have fx : f p = x := (Specializes.antisymm ((dy.map hf).trans (.of_eq hy))
    (specializes_iff_mem_closure.mpr p.property)).eq
  let q : K := ⟨p,hp,fx⟩
  have mem : g q ∈ (J : Set I) := hJ.symm ▸ mem_range_self q
  exact mem_iUnion₂.mpr ⟨_,mem,dy.mem_closed (cl _) (hg q)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
