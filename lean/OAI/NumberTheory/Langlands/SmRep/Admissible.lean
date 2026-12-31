module

public import OAI.NumberTheory.Langlands.SmRep.Avg
public import OAI.Topology.Langlands.CompactOpen

/-!
# Compact open invariants and admissibility
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ : SmRep G} {K : Subgroup G} {f : π.Hom σ} {g : σ.Hom τ}

lemma SES.fixed_exact (h : SES f g) (S : Set G) :
    Function.Exact (f.fixed S) (g.fixed S) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h.exact y).mp (congrArg Subtype.val hy)
    have xm := (f.mem_fixed_iff h.injective S x).mp (by rw [hx]; exact y.property)
    exact ⟨⟨x, xm⟩, Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((h.exact (f x)).mpr ⟨_,rfl⟩)

lemma Admissible.of_finite [FiniteDimensional ℂ π] : π.Admissible :=
  fun _ _ => by infer_instance

lemma Admissible.of_basis (h : ∀ S ∈ 𝓝 (1 : G),
    ∃ T ⊆ S, FiniteDimensional ℂ (π.fixed T)) : π.Admissible := by
  intro K hK
  obtain ⟨T,hT,_⟩ := h K (hK.mem_nhds K.one_mem)
  exact Module.Finite.of_injective (Submodule.inclusion (π.fixed_anti hT))
    (Submodule.inclusion_injective _)

lemma IsIso.finrank_fixed_eq (e : π.IsIso σ) (S : Set G) :
    Module.finrank ℂ (π.fixed S) = Module.finrank ℂ (σ.fixed S) := by
  obtain ⟨e⟩ := e
  exact (e.fixed S).finrank_eq

variable [IsTopologicalGroup G]

lemma Hom.fixed_surjective (f : π.Hom σ) (hf : Function.Surjective f)
    (hK : IsCompact (K : Set G)) : Function.Surjective (f.fixed K) := by
  intro y
  obtain ⟨x,hx⟩ := hf y
  refine ⟨⟨_, π.avg_mem hK x⟩, Subtype.ext ?_⟩
  change f (π.avg K x) = y
  rw [f.map_avg hK, hx, σ.avg_fixed hK y.property]

lemma SES.finrank_fixed_eq (h : SES f g) (hs : σ.Admissible) (hK : IsCO K) :
    Module.finrank ℂ (σ.fixed K) =
      Module.finrank ℂ (π.fixed K) + Module.finrank ℂ (τ.fixed K) := by
  have := hs K hK.isOpen
  have he : LinearMap.ker (g.fixed K) = LinearMap.range (f.fixed K) := by
    ext x; exact h.fixed_exact K x
  rw [← (g.fixed K).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (g.fixed_surjective h.surjective hK.isCompact), finrank_top,
    he, LinearMap.finrank_range_of_inj (f.fixed_injective h.injective K), add_comm]

lemma Admissible.fixed (h : π.Admissible) {S : Set G} (hS : S ∈ 𝓝 (1 : G)) :
    FiniteDimensional ℂ (π.fixed S) := by
  have op : IsOpen (Subgroup.closure S : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (mem_of_superset hS Subgroup.subset_closure)
  have eq : π.fixed (Subgroup.closure S) = π.fixed S := by
    ext x
    rw [π.fixed_iff_le, Subgroup.closure_le]
    exact ⟨fun h _ hk => h hk, fun h _ => h _⟩
  rw [← eq]
  exact h _ op

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

lemma exists_isCO_fixed (π : SmRep G) (x : π) :
    ∃ K : Subgroup G, IsCO K ∧ x ∈ π.fixed K := by
  obtain ⟨K,hK,h⟩ := exists_isCO_le (π.smooth x)
  exact ⟨K,hK,fun _ hk => h hk⟩

lemma exists_isCO_fixed_all (π : SmRep G) {S : Set π} (hS : S.Finite) :
    ∃ K : Subgroup G, IsCO K ∧ ∀ x ∈ S, x ∈ π.fixed K := by
  have he : (⋂ x ∈ S, (π.stabilizer x : Set G)) ∈ 𝓝 (1 : G) :=
    (biInter_mem hS).mpr fun x _ => π.smooth x
  obtain ⟨K,hK,h⟩ := exists_isCO_le he
  exact ⟨K,hK,fun x hx k hk => Set.mem_iInter₂.mp (h hk) x hx⟩

lemma Admissible.of_isCO
    (h : ∀ K : Subgroup G, IsCO K → FiniteDimensional ℂ (π.fixed K)) : π.Admissible := by
  apply of_basis
  intro S hS
  obtain ⟨K,hK,hKS⟩ := exists_isCO_le hS
  exact ⟨K,hKS,h K hK⟩

lemma Admissible.of_surjective (h : π.Admissible) (hf : Function.Surjective f) :
    σ.Admissible := by
  apply of_isCO
  intro K hK
  have := h K hK.isOpen
  exact Module.Finite.of_surjective _ (f.fixed_surjective hf hK.isCompact)

lemma SES.admissible (h : SES f g) (hp : π.Admissible) (ht : τ.Admissible) :
    σ.Admissible := by
  apply Admissible.of_isCO
  intro K hK
  have := hp K hK.isOpen
  have := ht K hK.isOpen
  exact Module.Finite.of_exact (h.fixed_exact K) (g.fixed_surjective h.surjective hK.isCompact)

lemma SES.admissible_iff (h : SES f g) :
    σ.Admissible ↔ π.Admissible ∧ τ.Admissible :=
  ⟨fun hs => ⟨hs.of_injective h.injective, hs.of_surjective h.surjective⟩,
   fun hs => h.admissible hs.1 hs.2⟩

namespace Hom

lemma injective_iff_fixed (f : π.Hom σ) :
    Function.Injective f ↔ ∀ K : Subgroup G, IsCO K → Function.Injective (f.fixed K) := by
  refine ⟨fun h K _ => f.fixed_injective h K, ?_⟩
  intro h
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨K,hK,hx'⟩ := π.exists_isCO_fixed x
  have h0 := (injective_iff_map_eq_zero _).mp (h K hK) ⟨x,hx'⟩ (Subtype.ext hx)
  exact congrArg Subtype.val h0

lemma surjective_iff_fixed (f : π.Hom σ) :
    Function.Surjective f ↔ ∀ K : Subgroup G, IsCO K → Function.Surjective (f.fixed K) := by
  refine ⟨fun h K hK => f.fixed_surjective h hK.isCompact, ?_⟩
  intro h y
  obtain ⟨K,hK,hy⟩ := σ.exists_isCO_fixed y
  obtain ⟨x,hx⟩ := h K hK ⟨y,hy⟩
  exact ⟨x,congrArg Subtype.val hx⟩

lemma injective_iff_surjective (f : π.Hom σ) (hp : π.Admissible) (hs : σ.Admissible)
    (he : ∀ K : Subgroup G, IsCO K → Module.finrank ℂ (π.fixed K) = Module.finrank ℂ (σ.fixed K)) :
    Function.Injective f ↔ Function.Surjective f := by
  rw [injective_iff_fixed, surjective_iff_fixed]
  refine forall_congr' fun K => forall_congr' fun hK => ?_
  have := hp K hK.isOpen
  have := hs K hK.isOpen
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (he K hK)

end Hom

end OAI.NumberTheory.Langlands.SmRep
