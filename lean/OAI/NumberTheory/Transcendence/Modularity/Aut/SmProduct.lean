module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTrace
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GRestricted
public import Mathlib.Basic.Complex.Basic

/-!
# Smooth representations of products, and traces: interface

One assembly node `OAI.NumberTheory.Transcendence.Modularity.ProductTheory`.
Methods also accessible via dot notation on `Rep.IsAI`, `Rep.IsAdm` etc.

* Recognizing admissible semisimple representations by traces on compact-open
  cosets.
* Isolating multiplicity-space traces under an additive identity, even tested
  only on differences by commutators.
* Binary products; admissibility and semisimplicity of multiplicity spaces.
* Restricted products: local factors of admissible irreducibles, slices and
  pure vectors, formulas for fixed dimensions and traces.

Here the main theory is over ℂ, at universe zero, on locally profinite groups.
For restricted products supply compact-openness explicitly as `hK` (no
`Fact` argument required here).
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

open OAI.NumberTheory.Transcendence.Modularity

section

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    {K : ∀ i, Subgroup (G i)} (π : Rep ℂ (R.RP K))
    (σ : ∀ i, Rep ℂ (G i)) (C : ∀ i, Submodule ℂ (σ i))

/-- Subspace cut out by local subspaces in chosen local factors. -/
def slice : Submodule ℂ π :=
  ⨅ i, ⨅ f : (π.pull (R.single K i)).Hom' (σ i), (C i).comap f.toLinearMap

theorem mem_slice {v : π} :
    v ∈ π.slice σ C ↔ ∀ i, ∀ f : (π.pull (R.single K i)).Hom' (σ i), f v ∈ C i := by
  simp [slice, Submodule.mem_iInf]

end

end Rep

namespace OAI.NumberTheory.Transcendence.Modularity

open Module Filter

class ProductTheory : Prop where
  /-- Traces determine admissible semisimple representations. -/
  isEquiv_of_cosetTrace
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {π τ : Rep.{0} ℂ G}
      (hp : π.IsAdm) (hps : π.IsSS) (ht : τ.IsAdm) (hts : τ.IsSS)
      (h : ∀ K : Subgroup G, K.IsCO → ∀ g, π.cosetTrace g K = τ.cosetTrace g K) :
      π.IsEquiv τ

  /-- Two spectra, each tested at a coset in the second factor; a partial
  trace identity against all tests on G insensitive to commutative summands
  implies cancellation on multiplicity spaces for non-commutative τ. -/
  isolate
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H']
      [LocallyCompactSpace H'] [TotallyDisconnectedSpace H']
      {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ (G × H')} {τ : Rep.{0} ℂ G}
      (hp : π.IsAdm) (hps : π.IsSS) (hs : σ.IsAdm) (hss : σ.IsSS) (ht : τ.IsAI)
      (hn : ∃ x y, ¬ Commute (τ.ρ x) (τ.ρ y))
      {K : Subgroup H} {K' : Subgroup H'} (hK : K.IsCO) (hK' : K'.IsCO)
      (a : H) (a' : H')
      (h : ∀ L : Subgroup G, L.IsCO →
        let F g := π.cosetTrace (g,a) (L.prod K) + σ.cosetTrace (g,a') (L.prod K')
        ∀ x y g : G, F (x*y*x⁻¹*y⁻¹*g) = F g) :
      (π.mult τ).cosetTrace a K + (σ.mult τ).cosetTrace a' K' = 0

  mult_adm
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ G}
      (hp : π.IsAdm) (hs : σ.IsAI) :
      (π.mult σ).IsAdm

  mult_ss
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ G}
      (hp : π.IsAdm) (hps : π.IsSS) (hs : σ.IsAI) :
      (π.mult σ).IsSS

  hasFactor_inl
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} (hp : π.IsAI) :
      π.HasFactor (MonoidHom.inl G H) (π.factor (MonoidHom.inl G H))

  hasFactor_inr
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} (hp : π.IsAI) :
      π.HasFactor (MonoidHom.inr G H) (π.factor (MonoidHom.inr G H))

  hasFactor_inl_iff
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ G}
      (hp : π.IsAI) (hs : σ.IsAI) :
      π.HasFactor (MonoidHom.inl G H) σ ↔ Nontrivial (π.mult σ)

  /-- Includes `(π.mult σ).IsAI`. -/
  hasFactor_mult
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {π : Rep.{0} ℂ (G × H)} {σ : Rep.{0} ℂ G}
      (hp : π.IsAI) (hs : π.HasFactor (MonoidHom.inl G H) σ) :
      π.HasFactor (MonoidHom.inr G H) (π.mult σ)

  hasFactor_single
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO) (i : ι) :
      π.HasFactor (R.single K i) (π.factor (R.single K i))

  hasFactor_away
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO) (S : Finset ι) :
      π.HasFactor (R.away K S).subtype (π.factor (R.away K S).subtype)

  hasFactor_prAway_single
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {S : Set ι} {τ : Rep.{0} ℂ (R.away K S)}
      (hp : τ.IsAI) (hK : ∀ i, (K i).IsCO) (i : ι) :
      τ.HasFactor ((R.prAway K S).comp (R.single K i))
        (τ.factor ((R.prAway K S).comp (R.single K i)))

  eventually_spherical_line
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i)) :
      ∀ᶠ i in cofinite, finrank ℂ ((σ i).Fixed (K i)) = 1

  slice_dim
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {C : ∀ i, Submodule ℂ (σ i)} (hc : ∀ i, Module.Finite ℂ (C i))
      (he : ∀ᶠ i in cofinite, C i = (σ i).Fixed (K i)) :
      Module.Finite ℂ (π.slice σ C) ∧ finrank ℂ (π.slice σ C) = ∏ᶠ i, finrank ℂ (C i)

  exists_pure
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {u : ∀ i, σ i} (hu : ∀ i, u i ≠ 0) (he : ∀ᶠ i in cofinite, u i ∈ (σ i).Fixed (K i)) :
      ∃ v : π, v ≠ 0 ∧ ∀ i, ∃ f : (σ i).Hom' (π.pull (R.single K i)), f (u i) = v

  finrank_fixed_box
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {U : ∀ i, Subgroup (G i)} (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i) :
      finrank ℂ (π.Fixed (R.box K U)) = ∏ᶠ i, finrank ℂ ((σ i).Fixed (U i))

  fixed_box_ne_bot
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {U : ∀ i, Subgroup (G i)} (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i) :
      π.Fixed (R.box K U) ≠ ⊥ ↔ ∀ i, (σ i).Fixed (U i) ≠ ⊥

  cosetTrace_box
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {U : ∀ i, Subgroup (G i)} (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i)
      (g : R.RP K) :
      π.cosetTrace g (R.box K U) = ∏ᶠ i, (σ i).cosetTrace (g i) (U i)

  isEquiv_of_single
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      {K : ∀ i, Subgroup (G i)} {π : Rep.{0} ℂ (R.RP K)}
      (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
      {τ : Rep.{0} ℂ (R.RP K)} (ht : τ.IsAI) (hf' : ∀ i, τ.HasFactor (R.single K i) (σ i)) :
      π.IsEquiv τ

  /-- Finite-product version. -/
  cosetTrace_pi
      {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
      [Fintype ι] [DecidableEq ι] {π : Rep.{0} ℂ (∀ i, G i)} (hp : π.IsAI)
      {σ : ∀ i, Rep.{0} ℂ (G i)} (hf : ∀ i, π.HasFactor (MonoidHom.mulSingle G i) (σ i))
      {U : ∀ i, Subgroup (G i)} (hu : ∀ i, (U i).IsCO)
      (g : ∀ i, G i) :
      π.cosetTrace g (Subgroup.pi Set.univ U) = ∏ i, (σ i).cosetTrace (g i) (U i)

end OAI.NumberTheory.Transcendence.Modularity

namespace Rep.IsAdm

export OAI.NumberTheory.Transcendence.Modularity.ProductTheory (isEquiv_of_cosetTrace isolate mult_adm mult_ss)

end Rep.IsAdm

namespace Rep.IsAI

export OAI.NumberTheory.Transcendence.Modularity.ProductTheory
  (hasFactor_inl hasFactor_inr hasFactor_inl_iff hasFactor_mult
   hasFactor_single hasFactor_away hasFactor_prAway_single
   eventually_spherical_line slice_dim exists_pure
   finrank_fixed_box fixed_box_ne_bot cosetTrace_box isEquiv_of_single cosetTrace_pi)

end Rep.IsAI
