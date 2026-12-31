module

public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
public import OAI.NumberTheory.Langlands.HilbRep.Mode
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.UOpsBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.ModeIrred
import OAI.RepresentationTheory.Langlands.Precompact
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-! Finite-dimensional subspaces lie in the sum of isotypic components. -/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

open Function _root_.Representation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {H : HilbRep G} (hu : H.Unitary)

include hu

/-- A finite-dimensional subrepresentation of a unitary representation
is unitarizable and continuous. -/
lemma Unitary.of_injective {X : FRep ℂ G}
    (f : IntertwiningMap X.ρ H.rep) (hf : Injective f) : X.UNITARY := by
  let r := LinearEquiv.ofInjective f.toLinearMap hf
  have cr (x) : Continuous (fun g => r (X.ρ g x)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g => f (X.ρ g x))
    simp_rw [f.isIntertwining]
    exact H.continuous_ρ _
  refine (FRep.UNITARY_iff _).mpr ⟨?_, ?_⟩
  · intro x l
    simpa [Function.comp_def] using
      (l.comp r.symm.toLinearMap).continuous_of_finiteDimensional.comp (cr x)
  · intro x l
    let L := LinearMap.toContinuousLinearMap (l.comp r.symm.toLinearMap)
    refine ⟨‖L‖ * ‖f x‖, fun g => ?_⟩
    have en : ‖r (X.ρ g x)‖ = ‖f x‖ := by
      change ‖f _‖ = _
      rw [f.isIntertwining]
      exact hu ..
    simpa [L, en] using L.le_opNorm (r (X.ρ g x))

private lemma Unitary.of_injective_mem {X : FRep ℂ G} (f : IntertwiningMap X.ρ H.rep)
    (hf : Injective f) (x : X) :
    f x ∈ ⨆ p : UDual G, H.Isotypic p.urep := by
  have hs := (hu.of_injective f hf).semisimple
  revert f x
  refine hs.induction (P := fun V => ∀ f : IntertwiningMap V.ρ H.rep, Injective f →
    ∀ x : V, f x ∈ ⨆ p : UDual G, H.Isotypic p.urep) ?_ ?_ ?_
  · intro V W e ih f hf x
    obtain ⟨e⟩ := e
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ih (f.comp e.toIntertwiningMap) (hf.comp e.injective) y
  · intro f hf x; rw [Subsingleton.elim x 0, map_zero]; exact zero_mem _
  · intro V W hV _ ih f hf x
    have ih₂ := ih (f.comp (V.inr W)) (hf.comp (fun _ _ h => congrArg Prod.snd h)) x.2
    let g := f.comp (V.inl W)
    have hv := hu.of_injective g (hf.comp (fun _ _ h => congrArg Prod.fst h))
    let p : UDual G := ⟨V.ucl hv, (V.simple_ucl hv).mpr hV⟩
    obtain ⟨e⟩ : p.rep.Iso V := V.ucl_iso hv
    rw [show x = V.inl W x.1 + V.inr W x.2 by exact Prod.ext (add_zero _).symm (zero_add _).symm,
      map_add]
    apply add_mem _ ih₂
    obtain ⟨y, hy⟩ := e.surjective x.1
    rw [← hy]
    exact le_iSup (fun p : UDual G => H.Isotypic p.urep) p
      (H.mem_isotypic _ (g.comp e.toIntertwiningMap) y)

lemma Unitary.finite_le_isotypics {S : Submodule ℂ H} [FiniteDimensional ℂ S]
    (hs : H.Stable S) : S ≤ ⨆ p : UDual G, H.Isotypic p.urep := by
  let X := FRep.of (H.rep.subrepresentation S hs)
  let f : IntertwiningMap X.ρ H.rep := ⟨S.subtype, fun _ => LinearMap.ext fun _ => rfl⟩
  intro x hx
  exact hu.of_injective_mem f Subtype.val_injective ⟨x, hx⟩

end OAI.NumberTheory.Langlands.HilbRep

end

/-! Density of mode subspaces under precompactness of orbits. -/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

open RepresentationTheory.Langlands

open Set

variable {K : Type*} [Group K] [TopologicalSpace K] {H : HilbRep (TimeGroup K)}

lemma Unitary.finite_le_modes (hu : H.Unitary) {S : Submodule ℂ H}
    [FiniteDimensional ℂ S] (hs : H.Stable S) :
    S ≤ ⨆ p : TimeMode K, H.mode p := by
  apply (hu.finite_le_isotypics hs).trans
  refine iSup_le fun X => ?_
  obtain ⟨p, rfl⟩ := TimeMode.irred_surjective X
  exact (H.isotypic_le_of_iso p.irred_iso).trans (le_iSup H.mode p)

lemma Unitary.denseModes_of_precompact (hu : H.Unitary)
    (h : ∀ x, IsCompact (closure (range (fun z => H.ρ z x)))) : H.DenseModes := by
  apply (dense_finite_of_precompact hu.iso h).mono
  intro x hx
  have : FiniteDimensional ℂ (H.cyclic x) := hx
  exact hu.finite_le_modes (H.stable_cyclic x) (H.mem_cyclic x)

end OAI.NumberTheory.Langlands.HilbRep
