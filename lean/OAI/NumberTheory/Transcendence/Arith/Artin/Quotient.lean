module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Basic

/-!
# Restriction and quotients of Artin representations

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {H : Type} [Group H] [TopologicalSpace H]

section
variable (f : H →* G) (hf : Continuous f)

theorem comp_rho (h : H) :
    (A.comp f hf).ρ h = A.ρ (f h) := rfl

@[simp] theorem ker_comp : (A.comp f hf).ρ.ker = A.ρ.ker.comap f := rfl

def homComp : A.Hom B →ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  toFun x := ⟨x.toLinearMap, fun h => x.isIntertwining' (f h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem homComp_apply (x : A.Hom B) (v : A.V) :
    A.homComp B f hf x v = x v := rfl

theorem homComp_injective : Function.Injective (A.homComp B f hf) :=
  fun _ _ h => DFunLike.ext _ _ (fun v => DFunLike.congr_fun h v)

def homCompEquiv (hs : Function.Surjective f) :
    A.Hom B ≃ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  __ := A.homComp B f hf
  invFun x := ⟨x.toLinearMap, hs.forall.mpr x.isIntertwining'⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_comp (hs : Function.Surjective f) :
    (A.comp f hf).pair (B.comp f hf) = A.pair B :=
  (A.homCompEquiv B f hf hs).finrank_eq.symm


def subrepComp (hs : Function.Surjective f) :
    Subrepresentation A.ρ ≃o Subrepresentation (A.comp f hf).ρ where
  toFun W := ⟨W.toSubmodule, fun h => W.apply_mem_toSubmodule (f h)⟩
  invFun W := ⟨W.toSubmodule, hs.forall.mpr W.apply_mem_toSubmodule⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem irred_comp (hs : Function.Surjective f) :
    (A.comp f hf).Irred ↔ A.Irred :=
  (A.subrepComp f hf hs).isSimpleOrder_iff.symm

end


section
variable (f : G →* H) (hs : Function.Surjective f)
  (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker)

def descended (hs : Function.Surjective f) (ha : f.ker ≤ A.ρ.ker) :
    Representation k H A.V :=
  (QuotientGroup.lift _ A.ρ ha).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hs).symm.toMonoidHom

omit [TopologicalSpace H] in
lemma descended_apply (g : G) : A.descended f hs ha (f g) = A.ρ g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hs
  change (QuotientGroup.lift _ A.ρ ha) (e.symm (e ↑g)) = _
  rw [e.symm_apply_apply]
  rfl

/-- Pass through an epimorphism. -/
@[implicit_reducible] def descend (hs : Function.Surjective f)
    (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker) : Artin k H where
  V := A.V
  ρ := A.descended f hs ha
  isOpen_ker := by
    rw [← Set.image_preimage_eq ((A.descended f hs ha).ker : Set H) hs]
    apply ho
    convert A.isOpen_ker using 1
    ext g
    change A.descended f hs ha (f g) = 1 ↔ A.ρ g = 1
    rw [descended_apply]

@[simp] theorem descend_apply (g : G) : (A.descend f hs ho ha).ρ (f g) = A.ρ g :=
  descended_apply ..


@[simp] theorem descend_comp (hf : Continuous f) : (A.descend f hs ho ha).comp f hf = A := by
  cases A
  dsimp only [comp, descend]
  congr 1
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply, descended_apply]

@[simp] theorem character_descend (g : G) :
    (A.descend f hs ho ha).character (f g) = A.character g := by
  rw [character_apply,descend_apply]
  rfl

end


def kernel : OpenNormalSubgroup G where
  toSubgroup := A.ρ.ker
  isOpen' := A.isOpen_ker
  isNormal' := MonoidHom.normal_ker _

section
variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]

/-- As a representation of a quotient group. -/
@[implicit_reducible]
def quotient (h : N ≤ A.ρ.ker) : Artin k (G ⧸ N) :=
  A.descend (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    QuotientGroup.isOpenMap_coe (by rwa [QuotientGroup.ker_mk'])

variable (h : N ≤ A.ρ.ker)

@[simp] theorem quotient_apply (g : G) :
    (A.quotient N h).ρ (g : G ⧸ N) = A.ρ g :=
  A.descend_apply ..

@[simp] theorem character_quotient (g : G) :
    (A.quotient N h).character (g : G ⧸ N) = A.character g :=
  A.character_descend ..

@[simp] theorem quotient_comp :
    (A.quotient N h).comp (QuotientGroup.mk' N) QuotientGroup.continuous_mk = A :=
  A.descend_comp ..

end


variable [IsTopologicalGroup G] [CompactSpace G]

theorem uniform_order : ∃ n : ℕ, 0 < n ∧ ∀ g, A.ρ g ^ n = 1 := by
  let N := A.kernel.toSubgroup
  refine ⟨Nat.card (G ⧸ N), Nat.card_pos, fun g => ?_⟩
  rw [← map_pow]
  change _ ∈ N
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_card_eq_one']

theorem finite_range : (Set.range A.ρ).Finite := by
  let B := A.quotient A.kernel.toSubgroup le_rfl
  exact (Set.finite_range B.ρ).subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨↑g, A.quotient_apply ..⟩)


end Artin

end OAI.NumberTheory.Transcendence
