module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Compact Lie quotients

`LieQuotient K` indexes Lie quotients of a compact topological group `K`.
A quotient is specified by its kernel; larger indices mean finer levels (smaller kernels).
The indices form an upper semilattice with bottom.
-/

public section

open Function Topology

namespace OAI.NumberTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Index for a quotient with compact Lie target. -/
@[ext]
structure LieQuotient (K : Type*) [Group K] [TopologicalSpace K] where
  kernel : Subgroup K
  normal : kernel.Normal
  lie : letI := normal; IsCompactLie (K ⧸ kernel)

namespace LieQuotient

variable (q : LieQuotient K)

attribute [instance] normal

/-- Quotient carrier (as a new type to give it the Borel σ-algebra). -/
def G : Type _ := K ⧸ q.kernel

instance : Group q.G := inferInstanceAs (Group (K ⧸ q.kernel))
instance : TopologicalSpace q.G := inferInstanceAs (TopologicalSpace (K ⧸ q.kernel))
instance : IsCompactLie q.G := q.lie
instance : MeasurableSpace q.G := borel _
instance : BorelSpace q.G := ⟨rfl⟩

/-- The canonical projection. -/
def proj : K →ₜ* q.G :=
  ⟨QuotientGroup.mk' q.kernel, QuotientGroup.continuous_mk⟩

theorem proj_surjective : Surjective q.proj :=
  QuotientGroup.mk'_surjective q.kernel

theorem isQuotientMap_proj : IsQuotientMap q.proj :=
  QuotientGroup.isQuotientMap_mk _

@[simp] theorem ker_proj : q.proj.toMonoidHom.ker = q.kernel :=
  QuotientGroup.ker_mk' _

theorem proj_eq_one (k : K) : q.proj k = 1 ↔ k ∈ q.kernel :=
  QuotientGroup.eq_one_iff k

theorem proj_eq (k l : K) : q.proj k = q.proj l ↔ k / l ∈ q.kernel := by
  rw [← q.proj_eq_one, map_div, div_eq_one]

theorem isClosed_kernel : IsClosed (q.kernel : Set K) := by
  have h : (q.kernel : Set K) = {k | q.proj k = 1} := Set.ext fun k ↦ (q.proj_eq_one k).symm
  rw [h]
  exact isClosed_eq (map_continuous _) continuous_const

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- Descend a continuous homomorphism. -/
def lift (f : K →ₜ* H) (h : q.kernel ≤ f.toMonoidHom.ker) : q.G →ₜ* H :=
  ⟨QuotientGroup.lift _ f.toMonoidHom h,
   q.isQuotientMap_proj.continuous_iff.mpr (map_continuous f)⟩

@[simp] theorem lift_proj (f : K →ₜ* H) (h) (k : K) : q.lift f h (q.proj k) = f k :=
  QuotientGroup.lift_mk q.kernel h k

instance : PartialOrder (LieQuotient K) :=
  .lift (fun q ↦ OrderDual.toDual q.kernel) (fun _ _ h ↦ LieQuotient.ext h)

variable {q} {r s : LieQuotient K}

theorem le_iff : q ≤ r ↔ r.kernel ≤ q.kernel := Iff.rfl

/-- Transition map, finer to coarser. -/
def projOfLE (h : q ≤ r) : r.G →ₜ* q.G :=
  r.lift q.proj (by rw [ker_proj]; exact h)

@[simp] theorem projOfLE_proj (h : q ≤ r) (k : K) :
    projOfLE h (r.proj k) = q.proj k := r.lift_proj _ _ _

theorem projOfLE_surjective (h : q ≤ r) : Surjective (projOfLE h) :=
  Surjective.of_comp (g := r.proj) q.proj_surjective

@[simp] theorem projOfLE_refl (h : q ≤ q) (x : q.G) : projOfLE h x = x := by
  obtain ⟨_, rfl⟩ := q.proj_surjective x
  simp

@[simp] theorem projOfLE_projOfLE (h : q ≤ r) (h' : r ≤ s) (x : s.G) :
    projOfLE h (projOfLE h' x) = projOfLE (h.trans h') x := by
  obtain ⟨_, rfl⟩ := s.proj_surjective x
  simp

section compact
variable [IsTopologicalGroup K] [CompactSpace K]

section ofHom

variable [IsLie H]

/-- Index associated to any continuous homomorphism to a group with NSS. -/
@[expose] def ofHom (f : K →ₜ* H) : LieQuotient K where
  kernel := f.toMonoidHom.ker
  normal := inferInstance
  lie := by
    let g : (K ⧸ f.toMonoidHom.ker) →ₜ* H :=
      ⟨QuotientGroup.kerLift f.toMonoidHom,
       (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (map_continuous f)⟩
    have : IsLie (K ⧸ f.toMonoidHom.ker) :=
      IsLie.of_injective g.toMonoidHom (map_continuous g) (QuotientGroup.kerLift_injective _)
    exact IsLie.isCompactLie _

@[simp] theorem kernel_ofHom (f : K →ₜ* H) : (ofHom f).kernel = f.toMonoidHom.ker := rfl

/-- Inclusion of the associated quotient into the target group. -/
def ofHomIncl (f : K →ₜ* H) : (ofHom f).G →ₜ* H :=
  (ofHom f).lift f le_rfl

theorem ofHomIncl_injective (f : K →ₜ* H) : Injective (ofHomIncl f) :=
  QuotientGroup.kerLift_injective f.toMonoidHom

@[simp] theorem ofHomIncl_proj (f : K →ₜ* H) (k : K) :
    ofHomIncl f ((ofHom f).proj k) = f k := (ofHom f).lift_proj _ _ _

end ofHom

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- Saturation of the defining predicate, useful to construct quotients with a chosen kernel. -/
theorem lie_of_eq_kernel {N : Subgroup K} [N.Normal] (h : q.kernel = N) :
    IsCompactLie (K ⧸ N) := by subst N; exact q.lie

instance : SemilatticeSup (LieQuotient K) where
  sup q r := {
    kernel := q.kernel ⊓ r.kernel
    normal := inferInstance
    lie := lie_of_eq_kernel (q := ofHom (q.proj.prod r.proj)) (by
      rw [kernel_ofHom, ← q.ker_proj, ← r.ker_proj]
      exact MonoidHom.ker_prod _ _)
  }
  le_sup_left q r := le_iff.mpr inf_le_left
  le_sup_right q r := le_iff.mpr inf_le_right
  sup_le _ _ _ h h' := le_iff.mpr (le_inf h h')

@[simp] theorem kernel_sup (q r : LieQuotient K) :
    (q ⊔ r).kernel = q.kernel ⊓ r.kernel := rfl

end compact

instance : OrderBot (LieQuotient K) where
  bot := {
    kernel := ⊤
    normal := inferInstance
    lie := by
      have : Subsingleton (K ⧸ (⊤ : Subgroup K)) := by
        have h (x : K ⧸ (⊤ : Subgroup K)) : x = 1 := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
          exact (QuotientGroup.eq_one_iff x).mpr trivial
        exact ⟨fun x y ↦ (h x).trans (h y).symm⟩
      exact {}
  }
  bot_le q := le_iff.mpr le_top

@[simp] theorem kernel_bot : (⊥ : LieQuotient K).kernel = ⊤ := rfl

instance : Nonempty (LieQuotient K) := ⟨⊥⟩

end LieQuotient
end OAI.NumberTheory.Langlands
