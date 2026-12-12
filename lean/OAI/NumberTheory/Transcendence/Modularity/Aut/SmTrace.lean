module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth
public import Mathlib.LinearAlgebra.Trace

/-!
# Traces on cosets

For π smooth admissible, K compact open, traces of g compressed to π^K.
No Haar normalization issues: `cosetTrace` corresponds to averaging over the
single coset gK (or Kg), total mass one. Thus on refining K to J, it partitions
as the average of the new traces.

Also pullback, twists, invariance under equivalence, identity and vanishing.
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

variable {R G H : Type*} [Field R] [Group G] [Group H]
  {K J : Subgroup G}

section

variable (π : Rep R G)

/-- Compressed action of g at K. -/
def cosetEnd (g : G) (K : Subgroup G) : Module.End R (π.Fixed K) :=
  π.avgFixed K ∘ₗ π.ρ g ∘ₗ (π.Fixed K).subtype

lemma coe_cosetEnd (g : G) (K : Subgroup G) (x : π.Fixed K) :
    (π.cosetEnd g K x : π) = π.avg K (π.ρ g x) := rfl

/-- Normalized coset trace. -/
def cosetTrace (g : G) (K : Subgroup G) : R :=
  LinearMap.trace R _ (π.cosetEnd g K)

lemma cosetTrace_def (g : G) (K : Subgroup G) :
    π.cosetTrace g K = LinearMap.trace R _ (π.cosetEnd g K) := rfl

lemma cosetEnd_mul_right (g : G) {k : G} (hk : k ∈ K) :
    π.cosetEnd (g*k) K = π.cosetEnd g K := by
  ext x
  simp only [coe_cosetEnd, map_mul, Module.End.mul_apply, π.mem_Fixed.mp x.2 k hk]

lemma cosetEnd_mul_left (g : G) {k : G} (hk : k ∈ K) :
    π.cosetEnd (k*g) K = π.cosetEnd g K := by
  ext x
  simp only [coe_cosetEnd, map_mul, Module.End.mul_apply, π.avg_ρ hk]

lemma cosetTrace_mul_right (g : G) {k : G} (hk : k ∈ K) :
    π.cosetTrace (g*k) K = π.cosetTrace g K := by
  rw [cosetTrace_def, cosetTrace_def, π.cosetEnd_mul_right g hk]

lemma cosetTrace_mul_left (g : G) {k : G} (hk : k ∈ K) :
    π.cosetTrace (k*g) K = π.cosetTrace g K := by
  rw [cosetTrace_def, cosetTrace_def, π.cosetEnd_mul_left g hk]

lemma cosetTrace_zero (g : G) (K : Subgroup G) [Subsingleton (π.Fixed K)] :
    π.cosetTrace g K = 0 := by
  rw [cosetTrace_def, show π.cosetEnd g K = 0 from LinearMap.ext fun _ =>
    Subsingleton.elim _ _, map_zero]

end

variable {π : Rep R G} {σ : Rep R G}

lemma trace_eq_of_equiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] {f : Module.End R V} {g : Module.End R W}
    (e : V ≃ₗ[R] W) (h : ∀ x, e (f x) = g (e x)) :
    LinearMap.trace R _ f = LinearMap.trace R _ g := by
  have : e.conj f = g := LinearMap.ext fun x => by
    rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  rw [← this, LinearMap.trace_conj']

lemma cosetTrace_twist (π : Rep R G) (χ : G →* R) (hχ : ∀ k ∈ K, χ k = 1) (g : G) :
    (π.twist χ).cosetTrace g K = χ g * π.cosetTrace g K := by
  rw [cosetTrace_def, cosetTrace_def, ← smul_eq_mul, ← map_smul]
  refine trace_eq_of_equiv (LinearEquiv.ofEq _ _ (π.Fixed_twist χ hχ)) fun x => Subtype.ext ?_
  change (π.twist χ).avg K ((π.twist χ).ρ g x) = χ g • π.avg K (π.ρ g x)
  rw [π.avg_twist hχ, twist_ρ, LinearMap.smul_apply, map_smul]

variable [CharZero R] [TopologicalSpace G] [IsTopologicalGroup G]

lemma IsEquiv.cosetTrace (e : π.IsEquiv σ) (h : π.IsSmooth)
    (hK : IsCompact (K : Set G)) (g : G) :
    π.cosetTrace g K = σ.cosetTrace g K :=
  trace_eq_of_equiv (e.equiv.fixed K) fun x => Subtype.ext (by
    change e.equiv (π.avg K (π.ρ g x)) = σ.avg K (σ.ρ g (e.equiv x))
    rw [e.equiv.map_avg h hK, e.equiv.map_ρ])

lemma IsSmooth.cosetTrace_pull [TopologicalSpace H] [IsTopologicalGroup H]
    (h : π.IsSmooth) {i : H →* G} (hi : Continuous i) {U : Subgroup H}
    (hU : IsCompact (U : Set H)) (g : H) :
    (π.pull i).cosetTrace g U = π.cosetTrace (i g) (U.map i) :=
  trace_eq_of_equiv (LinearEquiv.ofEq _ _ (π.Fixed_pull i U)) fun x => Subtype.ext
    (LinearMap.congr_fun (h.avg_pull hi hU) (π.ρ (i g) x))

lemma IsSmooth.cosetEnd_one (h : π.IsSmooth) (hK : IsCompact (K : Set G)) :
    π.cosetEnd 1 K = 1 := by
  ext x
  simp [coe_cosetEnd, h.avg_fixed hK]

lemma IsSmooth.coe_cosetEnd_of_normalizer (h : π.IsSmooth) (hK : IsCompact (K : Set G))
    {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G)) (x : π.Fixed K) :
    (π.cosetEnd g K x : π) = π.ρ g x := by
  rw [coe_cosetEnd, ← h.normalizer_avg hK hg, h.avg_fixed hK]

lemma IsAdm.cosetTrace_one (h : π.IsAdm) (hK : K.IsCO) :
    π.cosetTrace 1 K = finrank R (π.Fixed K) := by
  have := h.finite K hK.isOpen
  rw [cosetTrace_def, h.smooth.cosetEnd_one hK.isCompact, LinearMap.trace_one]

lemma IsAdm.cosetTrace_one_ne_zero (h : π.IsAdm) (hK : K.IsCO) :
    π.cosetTrace 1 K ≠ 0 ↔ Nontrivial (π.Fixed K) := by
  have := h.finite K hK.isOpen
  rw [h.cosetTrace_one hK, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Module.finrank_pos_iff]

lemma IsAdm.subsingleton_of_cosetTrace [T2Space G] [TotallyDisconnectedSpace G]
    [LocallyCompactSpace G] (h : π.IsAdm)
    (H : ∀ U : Subgroup G, U.IsCO → π.cosetTrace 1 U = 0) :
    Subsingleton π := by
  by_contra! hn
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  obtain ⟨U,hU,hxU⟩ := h.smooth.exists_co x
  exact (h.cosetTrace_one_ne_zero hU).mpr
    ⟨⟨⟨x,hxU⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩ (H U hU)

/-- Partition gK into the cosets grᵢJ. -/
lemma IsAdm.cosetTrace_partition (h : π.IsAdm) (hK : K.IsCO) (hJ : J.IsCO)
    (hle : J ≤ K) {ι : Type*} [Fintype ι] (r : ι → K)
    (hr : Function.Bijective (fun i => (r i : K ⧸ J.subgroupOf K))) (g : G) :
    ∑ i, π.cosetTrace (g * r i) J = Fintype.card ι * π.cosetTrace g K := by
  have := h.finite K hK.isOpen
  have := h.finite J hJ.isOpen
  let f := π.avgFixed K ∘ₗ (π.Fixed J).subtype
  let l := π.avgFixed J ∘ₗ π.ρ g ∘ₗ (π.Fixed K).subtype
  have c : f ∘ₗ l = π.cosetEnd g K := LinearMap.ext fun x => Subtype.ext
    (h.smooth.avg_avg_of_ge hJ.isCompact hle (π.ρ g x))
  have s : ∑ i, π.cosetEnd (g * r i) J = (Fintype.card ι : R) • (l ∘ₗ f) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    apply Subtype.ext
    simp only [Submodule.coe_sum, coe_cosetEnd, map_mul, Module.End.mul_apply]
    rw [← map_sum, ← map_sum, h.smooth.sum_avg_of_bijective hK.isCompact J r hr x.2,
      map_smul, map_smul]
    rfl
  unfold Rep.cosetTrace
  rw [← map_sum, s, map_smul, LinearMap.trace_comp_comm', c, smul_eq_mul]

end Rep
