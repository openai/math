module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Scalars

/-!
# Blocks and determinants of equivariant maps

`post A T` records postcomposition by T on equivariant maps from A.
Here we prove:
* Free block coordinates: for irreducible A these vary without constraints
  and collectively give a full set of coordinates for the equivariant T,
  over algebraically closed characteristic-zero coefficient field.
* For T fixed, `det (post A T)` is a multiplicative invariant of A.
* Such determinants on induced representations; determinant on
  subgroup invariants.

See also `Scalars` for compatibility of irreducibles, multiplicities etc.
and `HomBaseChange` for a more direct extension of Hom.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

open LinearMap (det)

theorem det_congr {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    {S : Module.End k V} {T : Module.End k W}
    (e : V ≃ₗ[k] W) (h : ∀ v, e (S v) = T (e v)) :
    det S = det T := by
  rw [← LinearMap.det_conj S e]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change e (S (e.symm w)) = T w
  rw [h, e.apply_symm_apply]

section
variable {C} (T : C.Hom C)

theorem det_post_of_pair_zero (h : A.pair C = 0) : det (post A T) = 1 :=
  LinearMap.det_eq_one_of_finrank_eq_zero h _

theorem det_post_iso (e : A.Iso B) : det (post A T) = det (post B T) :=
  (det_congr (preIso C e) (fun _ => rfl)).symm

variable [IsTopologicalGroup G]

theorem det_post_prod :
    det (post (A.prod B) T) = det (post A T) * det (post B T) := by
  rw [← LinearMap.det_prodMap]
  exact det_congr (homProdLeft A B C) (fun _ => rfl)

theorem isMultiplicative_det_post [CompactSpace G] [CharZero k] :
    IsMultiplicative (fun A => det (post A T)) :=
  ⟨det_post_of_pair_zero _ T (pair_null_left C),
    fun e => det_post_iso _ _ T (isoOfCharacter e),
    fun _ _ => det_post_prod _ _ T⟩


theorem det_post_coind [CompactSpace G]
    {H : Type} [Group H] [TopologicalSpace H]
    (W : Artin k H) (f : H →* G) (ho : IsOpenMap f) (hc : Continuous f)
    (hi : Function.Injective f) :
    det (post (W.coind f ho) T) = det (post W (C.homComp C f hc T)) :=
  det_congr (W.homFromCoind C f ho hc hi) (W.homFromCoind_naturality C f ho hc hi T)

omit [IsTopologicalGroup G] in
theorem det_post_comp
    {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (hc : Continuous f) (hs : Function.Surjective f) :
    det (post (A.comp f hc) (C.homComp C f hc T)) = det (post A T) :=
  (det_congr (A.homCompEquiv C f hc hs) (fun _ => rfl)).symm

end

section Fixed

variable {B C}

/-- Restrict an equivariant map to subgroup-fixed vectors. -/
def onFixed (H : Subgroup G) :
    B.Hom C →ₗ[k] (B.restrict H).ρ.invariants →ₗ[k] (C.restrict H).ρ.invariants where
  toFun T := T.toLinearMap.restrict (by
    intro v hv g
    change C.ρ g (T v) = T v
    rw [← T.map_rho]
    exact congrArg T (hv g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem onFixed_apply (H : Subgroup G) (T : B.Hom C)
    (v : (B.restrict H).ρ.invariants) :
    (onFixed H T v).val = T v.val := rfl


variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (ho : IsOpen (H : Set G))

theorem homPerm_post (T : B.Hom C) (v : (perm k ho).Hom B) :
    C.homPerm ho (post _ T v) = onFixed H T (B.homPerm ho v) := rfl

include ho in
theorem det_onFixed (T : C.Hom C) :
    det (onFixed H T) = det (post (perm k ho) T) :=
  (det_congr (C.homPerm ho) (homPerm_post ho T)).symm

end Fixed


section Blocks

variable {ι : Type} (R : ι → Artin k G)

/-- Coordinates via action on multiplicity spaces. -/
def blocks :
    B.Hom C →ₗ[k] ∀ i, (R i).Hom B →ₗ[k] (R i).Hom C :=
  LinearMap.pi (fun i => post (R i))

@[simp] theorem blocks_apply (T : B.Hom C) (i : ι) :
    blocks B C R T i = post (R i) T := rfl

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

variable (hc : ∀ j ∈ B.constituents, ∃ i, (R i).character = j.character)
include hc

/-- Coordinates determine a map if source constituents covered. -/
theorem blocks_injective : Function.Injective (blocks B C R) := by
  intro S T h
  refine IntertwiningMap.ext (B.ext_irred _ _ ?_)
  intro A ha p v
  by_cases hp : p = 0
  · subst p
    simp
  have ht := (A.pair_pos_iff B).mpr ⟨p,hp⟩
  rw [← mult_ofRep _ _ ha, ← mem_constituents] at ht
  obtain ⟨i,hi⟩ := hc _ ht
  let e : (R i).Iso A := isoOfCharacter hi
  obtain ⟨x,rfl⟩ := EquivLike.surjective e v
  exact DFunLike.congr_fun (DFunLike.congr_fun (congrFun h i)
    (p.comp e.toIntertwiningMap)) x

variable [IsAlgClosed k]

private theorem blocks_bijective_of_cover [Fintype ι] (hr : ∀ i, (R i).Irred)
    (hi : Function.Injective (fun i => (R i).character)) :
    Function.Bijective (blocks B C R) := by
  have hinj := blocks_injective B C R hc
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_linearMap]
  exact (isAdditive_pair_left C).of_sum_nsmul _ R _
    (character_decomp_of_family B R hr hi hc)

omit hc

/-- Free blocks for arbitrary distinct irreducibles. -/
theorem blocks_surjective (hr : ∀ i, (R i).Irred)
    (hi : Function.Injective (fun i => (R i).character)) :
    Function.Surjective (blocks B C R) := by
  intro u
  -- Pick a representative and prescribe a block at each constituent.
  have pick (j : B.constituents) :
      ∃ (D : Artin k G) (v : D.Hom B →ₗ[k] D.Hom C),
        D.character = j.val.character ∧
        ∀ T : B.Hom C, post D T = v →
          ∀ i, (R i).character = j.val.character → post (R i) T = u i := by
    by_cases h : ∃ i, (R i).character = j.val.character
    · obtain ⟨i,h⟩ := h
      refine ⟨R i,u i,h,fun _ ht l hl => ?_⟩
      obtain rfl : l = i := hi (hl.trans h.symm)
      exact ht
    · exact ⟨j.val.rep,0,j.val.character_rep,fun _ _ i hi => (h ⟨i,hi⟩).elim⟩
  choose D v hd hD using pick

  have hb := blocks_bijective_of_cover B C D
    (fun j hj => ⟨⟨j,hj⟩,hd _⟩)
    (fun j => (irred_congr ((hd j).trans j.val.character_rep.symm)).mpr j.val.irred)
    (fun j l e => Subtype.ext (Irr.ext ((hd j).symm.trans (e.trans (hd l)))))
  obtain ⟨T,hT⟩ := hb.surjective v
  refine ⟨T, funext fun i => ?_⟩
  by_cases ht : 0 < (R i).pair B
  · rw [← mult_ofRep _ _ (hr i), ← mem_constituents] at ht
    exact hD ⟨_,ht⟩ T (congrFun hT _) i rfl
  · have : Subsingleton ((R i).Hom B) :=
      Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos ht)
    exact Subsingleton.elim ..

end Blocks


section Naturality
open scoped TensorProduct

variable {B C} [IsTopologicalGroup G] (L : Type) [Field L] [Algebra k L]

theorem post_baseChangeHomEquiv (T : B.Hom C) (x : L ⊗[k] A.Hom B) :
    post (A.baseChange L) (B.baseChangeHomEquiv C L (1 ⊗ₜ T))
      (A.baseChangeHomEquiv B L x) =
    A.baseChangeHomEquiv C L (LinearMap.baseChange L (post A T) x) := by
  induction x with
  | add x y ih ih' => simp [ih,ih']
  | tmul c p =>
    apply IntertwiningMap.ext
    rw [post_apply, IntertwiningMap.comp_toLinearMap,
      baseChangeHomEquiv_tmul, baseChangeHomEquiv_tmul,
      one_smul, LinearMap.comp_smul, LinearMap.baseChange_tmul,
      baseChangeHomEquiv_tmul, post_apply, IntertwiningMap.comp_toLinearMap,
      LinearMap.baseChange_comp]

end Naturality

end Artin

end OAI.NumberTheory.Transcendence
