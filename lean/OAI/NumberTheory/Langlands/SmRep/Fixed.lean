module

public import OAI.NumberTheory.Langlands.SmRep.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Fixed subspaces and local constancy
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section

variable (π : SmRep G)

lemma ρ_inv_ρ (g : G) (x : π) : π.ρ g⁻¹ (π.ρ g x) = x := by
  rw [← ρ_mul, inv_mul_cancel, ρ_one]

lemma ρ_ρ_inv (g : G) (x : π) : π.ρ g (π.ρ g⁻¹ x) = x := by
  rw [← ρ_mul, mul_inv_cancel, ρ_one]

lemma ρ_bijective (g : G) : Function.Bijective (π.ρ g) :=
  ⟨Function.LeftInverse.injective (π.ρ_inv_ρ g), fun x => ⟨_, π.ρ_ρ_inv g x⟩⟩

lemma fixed_anti : Antitone π.fixed :=
  fun _ _ h _ hx g hg => hx g (h hg)

lemma ρ_mem_fixed (g : G) {S T : Set G} (h : ∀ t ∈ T, g⁻¹ * t * g ∈ S)
    {x : π} (hx : x ∈ π.fixed S) : π.ρ g x ∈ π.fixed T := by
  intro t ht
  rw [← ρ_mul]
  calc
    _ = π.ρ g (π.ρ (g⁻¹ * t * g) x) := by rw [← ρ_mul, ← mul_assoc, mul_inv_cancel_left]
    _ = π.ρ g x := by rw [hx _ (h _ ht)]

def stabilizer (x : π) : Subgroup G where
  carrier := {g | π.ρ g x = x}
  one_mem' := π.ρ_one x
  mul_mem' {g k} hg hk := by
    change π.ρ _ x = x
    rw [ρ_mul, show π.ρ k x = x from hk]
    exact hg
  inv_mem' {g} hg := by
    apply (π.ρ_bijective g).injective
    rw [ρ_ρ_inv]
    exact (show π.ρ g x = x from hg).symm

@[simp] lemma mem_stabilizer (x : π) (g : G) : g ∈ π.stabilizer x ↔ π.ρ g x = x :=
  Iff.rfl

lemma fixed_iff_le (K : Subgroup G) (x : π) :
    x ∈ π.fixed K ↔ K ≤ π.stabilizer x :=
  ⟨fun h _ => h _, fun h _ hk => h hk⟩

variable [IsTopologicalGroup G]

lemma locallyConstant_ρ (x : π) : IsLocallyConstant (fun g => π.ρ g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous (fun k => g⁻¹ * k) by fun_prop).tendsto g
  filter_upwards [h.eventually (π.smooth x)] with k hk
  calc
    π.ρ k x = π.ρ g (π.ρ (g⁻¹ * k) x) := by rw [← ρ_mul, mul_inv_cancel_left]
    _ = π.ρ g x := congrArg _ hk

lemma isOpen_stabilizer (x : π) : IsOpen (π.stabilizer x : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ (π.smooth x)

lemma finite_image_ρ (x : π) {S : Set G} (hS : IsCompact S) :
    ((fun g => π.ρ g x) '' S).Finite := by
  have := isCompact_iff_compactSpace.mp hS
  rw [Set.image_eq_range]
  exact ((π.locallyConstant_ρ x).comp_continuous continuous_subtype_val).range_finite

end

variable {π σ : SmRep G}

namespace Hom

lemma mem_fixed (f : π.Hom σ) {S : Set G} {x : π} (hx : x ∈ π.fixed S) :
    f x ∈ σ.fixed S := by
  intro g hg
  rw [← f.comm, hx g hg]

lemma mem_fixed_iff (f : π.Hom σ) (hf : Function.Injective f) (S : Set G) (x : π) :
    f x ∈ σ.fixed S ↔ x ∈ π.fixed S := by
  refine ⟨fun h g hg => hf ?_, f.mem_fixed⟩
  rw [f.comm, h g hg]

def fixed (f : π.Hom σ) (S : Set G) : π.fixed S →ₗ[ℂ] σ.fixed S :=
  f.toLinearMap.restrict fun _ => f.mem_fixed

@[simp]
lemma coe_fixed (f : π.Hom σ) (S : Set G) (x : π.fixed S) :
    (f.fixed S x : σ) = f x := rfl

lemma fixed_injective (f : π.Hom σ) (hf : Function.Injective f) (S : Set G) :
    Function.Injective (f.fixed S) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

end Hom

lemma Iso.mem_fixed_iff (e : π.Iso σ) (S : Set G) (x : π) :
    e x ∈ σ.fixed S ↔ x ∈ π.fixed S :=
  e.toHom.mem_fixed_iff e.injective S x

def Iso.fixed (e : π.Iso σ) (S : Set G) : π.fixed S ≃ₗ[ℂ] σ.fixed S :=
  LinearEquiv.ofLinearMap (e.toHom.fixed S) (e.symm.toHom.fixed S)
    (LinearMap.ext fun _ => Subtype.ext (e.apply_symm_apply _))
    (LinearMap.ext fun _ => Subtype.ext (e.symm_apply_apply _))

@[simp] lemma Iso.coe_fixed (e : π.Iso σ) (S : Set G) (x : π.fixed S) :
    (e.fixed S x : σ) = e x := rfl

lemma Admissible.of_injective (h : σ.Admissible) {f : π.Hom σ} (hf : Function.Injective f) :
    π.Admissible := by
  intro K hK
  have := h K hK
  exact .of_injective (f.fixed K) (f.fixed_injective hf _)

lemma IsIso.admissible (e : π.IsIso σ) (h : π.Admissible) : σ.Admissible := by
  obtain ⟨e⟩ := e
  exact h.of_injective (f := e.symm.toHom) e.symm.injective

lemma IsIso.admissible_iff (e : π.IsIso σ) : π.Admissible ↔ σ.Admissible :=
  ⟨e.admissible, e.symm.admissible⟩

end OAI.NumberTheory.Langlands.SmRep
