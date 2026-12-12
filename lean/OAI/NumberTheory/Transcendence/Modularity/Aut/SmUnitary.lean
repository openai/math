module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Semisimplicity from an anisotropic form

An admissible representation of a locally profinite group (characteristic zero)
is semisimple if it admits an anisotropic sesquilinear form respected up to
similitude. No symmetry condition; no positivity condition (anisotropy suffices).
Use averaging and finite-dimensionality on compact-open invariants to
get that orthogonals give complements.

Compare the finite-dimensional Hermitian case in `OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag`.

-/

@[expose] public section
noncomputable section

open Function

variable {R : Type*} [Field R] {σ : R →+* R}

namespace Submodule

variable {V : Type*} [AddCommGroup V] [Module R V] (S : Submodule R V)
  (B : V →ₛₗ[σ] V →ₗ[R] R)

theorem disjoint_orthogonalBilin (h : ∀ x ∈ S, x ≠ 0 → B x x ≠ 0) :
    Disjoint S (S.orthogonalBilin B) :=
  disjoint_def.mpr fun x hx hx' =>
    not_ne_iff.mp fun hn => h x hx hn (hx' x hx)

/-- A finite-dimensional subspace disjoint from its orthogonal is
complementary to its orthogonal. -/
theorem isCompl_orthogonalBilin [Module.Finite R S] (h : Disjoint S (S.orthogonalBilin B)) :
    IsCompl S (S.orthogonalBilin B) := by
  let b := Module.finBasis R S
  let f := LinearMap.pi fun i => B (b i)
  have hf (x : V) (hx : f x = 0) : x ∈ S.orthogonalBilin B := by
    have he : (B.flip x).domRestrict S = 0 := b.ext fun i => congrFun hx i
    exact fun y hy => DFunLike.congr_fun he ⟨y, hy⟩
  have hinj : Injective (f.domRestrict S) :=
    (injective_iff_map_eq_zero _).mpr fun x hx =>
      Subtype.ext (disjoint_def.mp h x x.2 (hf x hx))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    b.equivFun.finrank_eq).mp hinj
  refine ⟨h, codisjoint_iff_le_sup.mpr fun x _ => ?_⟩
  obtain ⟨y, hy : f y = _⟩ := hsur (f x)
  exact mem_sup.mpr ⟨y, y.2, x - y, hf _ (by rw [map_sub, hy, sub_self]), add_sub_cancel ..⟩

end Submodule

namespace Rep

variable {G : Type*} [Group G] {π : Rep R G}
  (B : π →ₛₗ[σ] π →ₗ[R] R)

/-- Here "respects" means up to similitude. -/
def Respects (π : Rep R G) (B : π →ₛₗ[σ] π →ₗ[R] R) : Prop :=
  ∀ g, ∃ c, ∀ x y, B (π.ρ g x) (π.ρ g y) = c * B x y

namespace Sub

def orthogonal (W : π.Sub) (hB : π.Respects B) : π.Sub where
  toSubmodule := W.toSubmodule.orthogonalBilin B
  apply_mem_toSubmodule g x hx y hy := by
    obtain ⟨c, hc⟩ := hB g
    rw [← π.ρ.self_inv_apply g y, hc, hx _ (W.apply_mem g⁻¹ hy), mul_zero]

theorem mem_orthogonal (W : π.Sub) (hB : π.Respects B) (x : π) :
    x ∈ W.orthogonal B hB ↔ ∀ y ∈ W, B y x = 0 := Iff.rfl

end Sub

variable [CharZero R] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}

theorem IsSmooth.apply_avg_sl (hp : π.IsSmooth) (hK : IsCompact (K : Set G))
    {S V : Type*} [Semiring S] [AddCommGroup V] [Module S V] {τ : R →+* S}
    (f : π →ₛₗ[τ] V) (hf : ∀ g ∈ K, ∀ x, f (π.ρ g x) = f x) (x : π) :
    f (π.avg K x) = f x :=
  letI := Module.compHom V τ
  hp.apply_avg hK (LinearMap.mk f.toAddHom f.map_smul') hf x

theorem IsSmooth.avg_self_adjoint_of_inv (hp : π.IsSmooth) (hK : IsCompact (K : Set G))
    (hB : ∀ g ∈ K, ∀ x y, B (π.ρ g x) (π.ρ g y) = B x y)
    (x y : π) :
    B (π.avg K x) y = B x (π.avg K y) := by
  trans B (π.avg K x) (π.avg K y)
  · refine (hp.apply_avg hK _ (fun g hg z => ?_) y).symm
    exact (congrArg (fun a => B a (π.ρ g z)) (π.ρ_avg hg x).symm).trans (hB g hg _ _)
  · refine hp.apply_avg_sl hK (B.flip _) (fun g hg z => ?_) x
    exact (congrArg (B (π.ρ g z)) (π.ρ_avg hg y).symm).trans (hB g hg _ _)

theorem IsSmooth.avg_self_adjoint (hp : π.IsSmooth) (hK : IsCompact (K : Set G))
    (h : ∀ v, v ≠ 0 → B v v ≠ 0) (hB : π.Respects B)
    (x y : π) :
    B (π.avg K x) y = B x (π.avg K y) := by
  by_cases hz : π.Fixed K = ⊥
  · have ha (z) : π.avg K z = 0 := Submodule.mem_bot R |>.mp (hz ▸ π.avg_mem K z)
    simp [ha]
  refine hp.avg_self_adjoint_of_inv B hK (fun g hg => ?_) x y
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨c, hc⟩ := hB g
  have he : c = 1 := mul_right_cancel₀ (h v hne) (by
    rw [← hc, one_mul, π.mem_Fixed.mp hv g hg])
  simpa only [he, one_mul] using hc

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem IsAdm.isCompl_orthogonal (hp : π.IsAdm)
    (h : ∀ v, v ≠ 0 → B v v ≠ 0) (hB : π.Respects B)
    (W : π.Sub) :
    IsCompl W (W.orthogonal B hB) := by
  have hd (S : Submodule R π) := S.disjoint_orthogonalBilin B (fun x _ => h x)
  rw [Subrepresentation.isCompl_iff]
  refine ⟨hd _, codisjoint_iff_le_sup.mpr fun x _ => ?_⟩
  obtain ⟨K, hK, hx⟩ := hp.smooth.exists_co x
  have := hp.finite K hK.isOpen
  let S := W.toSubmodule ⊓ π.Fixed K
  have : Module.Finite R S :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective (show S ≤ _ from inf_le_right))
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((S.isCompl_orthogonalBilin B (hd S)).sup_eq_top.ge
      (show x ∈ (⊤ : Submodule R π) from Submodule.mem_top))
  refine Submodule.mem_sup.mpr ⟨u, hu.1, v, ?_, rfl⟩
  have hvK : v ∈ π.Fixed K := (π.Fixed K).add_mem_iff_right hu.2 |>.mp hx
  intro w hw
  rw [← hp.smooth.avg_of_mem hK.isCompact hvK,
    ← hp.smooth.avg_self_adjoint B hK.isCompact h hB]
  exact hv _ ⟨hp.smooth.avg_mem_sub W hK.isCompact hw, π.avg_mem _ _⟩

theorem IsAdm.ss_form (hp : π.IsAdm) (B : π →ₛₗ[σ] π →ₗ[R] R)
    (h : ∀ v, v ≠ 0 → B v v ≠ 0)
    (hB : ∀ g, ∃ c, ∀ x y, B (π.ρ g x) (π.ρ g y) = c * B x y) :
    π.IsSS :=
  show ComplementedLattice π.Sub from
  ⟨fun W => ⟨_, hp.isCompl_orthogonal B h hB W⟩⟩

end Rep
