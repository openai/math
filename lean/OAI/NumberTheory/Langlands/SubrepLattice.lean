module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Lattice of subrepresentations

API for arbitrary sums, intersections, images and preimages.
Here we extend Mathlib directly on the underlying monoid representations,
in the additive group case.
-/

@[expose] public section

set_option autoImplicit false

variable {k G U V W : Type*} [Ring k] [Monoid G]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]
  {ρ : Representation k G U} {σ : Representation k G V} {τ : Representation k G W}
  {ι : Sort*} (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ)

namespace OAI.NumberTheory.Langlands.Subrepresentation
open _root_.Subrepresentation
open Langlands

theorem mem_toSubmodule {S : Subrepresentation ρ} {x : U} : x ∈ S.toSubmodule ↔ x ∈ S :=
  Iff.rfl

@[simp] theorem zero_mem (S : Subrepresentation ρ) : (0 : U) ∈ S :=
  S.toSubmodule.zero_mem

theorem add_mem (S : Subrepresentation ρ) {x y : U} : x ∈ S → y ∈ S → x + y ∈ S :=
  S.toSubmodule.add_mem

theorem sub_mem (S : Subrepresentation ρ) {x y : U} : x ∈ S → y ∈ S → x - y ∈ S :=
  S.toSubmodule.sub_mem

theorem smul_mem (S : Subrepresentation ρ) (a : k) {x : U} : x ∈ S → a • x ∈ S :=
  S.toSubmodule.smul_mem a

theorem apply_mem (S : Subrepresentation ρ) (a : G) {x : U} : x ∈ S → ρ a x ∈ S :=
  fun h => S.apply_mem_toSubmodule a h

@[simp] theorem mem_bot {x : U} : x ∈ (⊥ : Subrepresentation ρ) ↔ x = 0 := Iff.rfl
@[simp] theorem mem_top {x : U} : x ∈ (⊤ : Subrepresentation ρ) := trivial
@[simp] theorem mem_inf {S T : Subrepresentation ρ} {x : U} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

theorem mem_sup {S T : Subrepresentation ρ} {x : U} :
    x ∈ S ⊔ T ↔ ∃ y ∈ S, ∃ z ∈ T, y + z = x :=
  Submodule.mem_sup

@[simp] theorem toSubmodule_top : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl
@[simp] theorem toSubmodule_bot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_le {S T : Subrepresentation ρ} :
    S.toSubmodule ≤ T.toSubmodule ↔ S ≤ T := Iff.rfl

theorem disjoint_iff_disjoint {S T : Subrepresentation ρ} :
    Disjoint S T ↔ Disjoint S.toSubmodule T.toSubmodule := by
  rw [disjoint_iff, disjoint_iff, Subrepresentation.ext_iff]
  rfl

theorem codisjoint_iff_codisjoint {S T : Subrepresentation ρ} :
    Codisjoint S T ↔ Codisjoint S.toSubmodule T.toSubmodule := by
  rw [codisjoint_iff, codisjoint_iff, Subrepresentation.ext_iff]
  rfl

theorem isCompl_iff_isCompl {S T : Subrepresentation ρ} :
    IsCompl S T ↔ IsCompl S.toSubmodule T.toSubmodule := by
  simp only [isCompl_iff, disjoint_iff_disjoint, codisjoint_iff_codisjoint]

instance : InfSet (Subrepresentation ρ) where
  sInf s := ⟨⨅ S ∈ s, S.toSubmodule, by
    simp only [Submodule.mem_iInf]
    exact fun a x hx S hS => S.apply_mem_toSubmodule a (hx S hS)⟩

instance : SupSet (Subrepresentation ρ) where
  sSup s := ⟨⨆ S ∈ s, S.toSubmodule, by
    intro a
    change (⨆ S ∈ s, S.toSubmodule) ≤ Submodule.comap (ρ a) (⨆ S ∈ s, S.toSubmodule)
    refine iSup₂_le fun S hS x hx => Submodule.mem_comap.mpr ?_
    exact (le_iSup₂ (f := fun (T : Subrepresentation ρ) (_ : T ∈ s) => T.toSubmodule) S hS)
      (S.apply_mem_toSubmodule a hx)⟩

instance : CompleteLattice (Subrepresentation ρ) :=
  toSubmodule_injective.completeLattice _
    toSubmodule_le Iff.rfl toSubmodule_sup toSubmodule_inf
    (fun _ => rfl) (fun _ => rfl) rfl rfl

theorem toSubmodule_sSup (s : Set (Subrepresentation ρ)) :
    (sSup s).toSubmodule = ⨆ S ∈ s, S.toSubmodule := rfl

theorem toSubmodule_sInf (s : Set (Subrepresentation ρ)) :
    (sInf s).toSubmodule = ⨅ S ∈ s, S.toSubmodule := rfl

@[simp] theorem toSubmodule_iSup (S : ι → Subrepresentation ρ) :
    (⨆ i, S i).toSubmodule = ⨆ i, (S i).toSubmodule := by
  rw [iSup, toSubmodule_sSup, iSup_range]

@[simp] theorem toSubmodule_iInf (S : ι → Subrepresentation ρ) :
    (⨅ i, S i).toSubmodule = ⨅ i, (S i).toSubmodule := by
  rw [iInf, toSubmodule_sInf, iInf_range]

@[simp] theorem mem_iInf {S : ι → Subrepresentation ρ} {x : U} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  simp only [← mem_toSubmodule, toSubmodule_iInf, Submodule.mem_iInf]

/-! ### Images and preimages -/

def map (S : Subrepresentation ρ) : Subrepresentation σ :=
  ⟨S.toSubmodule.map f.toLinearMap, by
    intro a x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨_, S.apply_mem a hy, f.isIntertwining _ _ a y⟩⟩

def comap (T : Subrepresentation σ) : Subrepresentation ρ :=
  ⟨T.toSubmodule.comap f.toLinearMap, by
    intro a x hx
    change f (ρ a x) ∈ T
    rw [f.isIntertwining]
    exact T.apply_mem a hx⟩

variable (S : Subrepresentation ρ) (T : Subrepresentation σ)

@[simp] theorem toSubmodule_map : (S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap := rfl
@[simp] theorem toSubmodule_comap :
    (T.comap f).toSubmodule = T.toSubmodule.comap f.toLinearMap := rfl

theorem map_comap_eq : (T.comap f).map f = f.range ⊓ T :=
  Subrepresentation.ext (Submodule.map_comap_eq _ _)

theorem comap_map_eq : (S.map f).comap f = S ⊔ f.ker :=
  Subrepresentation.ext (Submodule.comap_map_eq _ _)

@[simp] theorem map_top : (⊤ : Subrepresentation ρ).map f = f.range :=
  Subrepresentation.ext (Submodule.map_top _)

@[simp] theorem comap_bot : (⊥ : Subrepresentation σ).comap f = f.ker :=
  Subrepresentation.ext (Submodule.comap_bot _)

theorem map_comp : S.map (g.comp f) = (S.map f).map g :=
  Subrepresentation.ext (Submodule.map_comp _ _ _)

theorem comap_comp (P : Subrepresentation τ) : P.comap (g.comp f) = (P.comap g).comap f := rfl

theorem gc_map_comap : GaloisConnection (map f) (comap f) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem le_comap_map : S ≤ (S.map f).comap f := (gc_map_comap f).le_u_l S
theorem map_comap_le : (T.comap f).map f ≤ T := (gc_map_comap f).l_u_le T

theorem map_sup (S' : Subrepresentation ρ) : (S ⊔ S').map f = S.map f ⊔ S'.map f :=
  (gc_map_comap f).l_sup
theorem comap_inf (T' : Subrepresentation σ) : (T ⊓ T').comap f = T.comap f ⊓ T'.comap f :=
  (gc_map_comap f).u_inf

theorem map_iSup (S : ι → Subrepresentation ρ) : (⨆ i, S i).map f = ⨆ i, (S i).map f :=
  (gc_map_comap f).l_iSup
theorem comap_iInf (T : ι → Subrepresentation σ) : (⨅ i, T i).comap f = ⨅ i, (T i).comap f :=
  (gc_map_comap f).u_iInf

@[simp] theorem map_bot : (⊥ : Subrepresentation ρ).map f = ⊥ := (gc_map_comap f).l_bot
@[simp] theorem comap_top : (⊤ : Subrepresentation σ).comap f = ⊤ := (gc_map_comap f).u_top

variable {f S T}

theorem mem_map {x : V} : x ∈ S.map f ↔ ∃ y ∈ S, f y = x :=
  Submodule.mem_map

@[simp] theorem mem_comap {x : U} : x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

theorem map_le_iff_le_comap : S.map f ≤ T ↔ S ≤ T.comap f := gc_map_comap f S T

theorem map_mono : Monotone (map f) := (gc_map_comap f).monotone_l
theorem comap_mono : Monotone (comap f) := (gc_map_comap f).monotone_u

theorem map_comap_eq_self (h : T ≤ f.range) : (T.comap f).map f = T := by
  rw [map_comap_eq, inf_of_le_right h]

theorem comap_map_eq_self (h : f.ker ≤ S) : (S.map f).comap f = S := by
  rw [comap_map_eq, sup_of_le_left h]

end OAI.NumberTheory.Langlands.Subrepresentation

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Representation.IntertwiningMap
open _root_.Representation _root_.Representation.IntertwiningMap

theorem ker_comp : (g.comp f).ker = g.ker.comap f := rfl

theorem range_comp : (g.comp f).range = f.range.map g := by
  simp only [← Subrepresentation.map_top, Subrepresentation.map_comp]

theorem ker_eq_bot : f.ker = ⊥ ↔ Function.Injective f :=
  Subrepresentation.ext_iff.trans LinearMap.ker_eq_bot

theorem range_eq_top : f.range = ⊤ ↔ Function.Surjective f :=
  Subrepresentation.ext_iff.trans LinearMap.range_eq_top

theorem ker_eq_top : f.ker = ⊤ ↔ f = 0 := by
  rw [Subrepresentation.ext_iff, ← (toLinearMap_injective ρ σ).eq_iff]
  exact LinearMap.ker_eq_top

theorem range_eq_bot : f.range = ⊥ ↔ f = 0 := by
  rw [Subrepresentation.ext_iff, ← (toLinearMap_injective ρ σ).eq_iff]
  exact LinearMap.range_eq_bot

end OAI.NumberTheory.Langlands.Representation.IntertwiningMap

namespace OAI.NumberTheory.Langlands.Subrepresentation
open _root_.Subrepresentation

variable {f}

theorem comap_map_eq_of_injective (hf : Function.Injective f) (S : Subrepresentation ρ) :
    (S.map f).comap f = S := by
  rw [comap_map_eq, f.ker_eq_bot.mpr hf, sup_bot_eq]

theorem map_comap_eq_of_surjective (hf : Function.Surjective f) (T : Subrepresentation σ) :
    (T.comap f).map f = T := by
  rw [map_comap_eq, f.range_eq_top.mpr hf, top_inf_eq]

/-- Transport of subrepresentations along an equivalence. -/
def congrEquiv (e : ρ.Equiv σ) : Subrepresentation ρ ≃o Subrepresentation σ where
  toFun := map e.toIntertwiningMap
  invFun := comap e.toIntertwiningMap
  left_inv := comap_map_eq_of_injective e.toLinearEquiv.injective
  right_inv := map_comap_eq_of_surjective e.toLinearEquiv.surjective
  map_rel_iff' := by
    intro S T
    change S.map _ ≤ T.map _ ↔ _
    rw [map_le_iff_le_comap, comap_map_eq_of_injective e.toLinearEquiv.injective]

end OAI.NumberTheory.Langlands.Subrepresentation
