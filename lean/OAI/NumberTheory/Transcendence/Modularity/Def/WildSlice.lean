module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildProbe
public import OAI.NumberTheory.Transcendence.Modularity.CNL.CISpec

/-!
# Slices and differential bound interface

Slices are compact local F_p algebras with continuous representation
of determinant mod-p cyclotomic, reducing to the given residual representation
and generating densely up to constants.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


variable {p : Nat.Primes} {ρ : Residual p}

def constants (A : CNL (k p)) : Set A :=
  {x | x = 0 ∨ IsOfFinOrder x} ∩ Set.range (fun y : A => y ^ p.val)

def entries {A : Type} [CommRing A] (u : GR (G p) A) : Set A :=
  Set.range (fun s : Spot p => s.atVal u)

structure Slice (ρ : Residual p) {A : CNL (k p)} (u : GR (G p) A) : Prop where
  cont : Continuous u
  red : u.map (residue A) = ρ.map ((residue A).comp (algebraMap _ A))
  det (g) : (u g).det.val = algebraMap (k p) A (cycRed p g).val
  dense : Dense (Algebra.adjoin (k p) (constants A ∪ entries u) : Set A)

def SliceBound : Prop :=
  ∀ {p : Nat.Primes}, p.val ≤ 5 → ∀ {ρ : Residual p} {A : CNL (k p)} {u : GR (G p) A},
    Slice ρ u → CNL.DifferentialBound A 6

variable {A B : CNL (k p)} {u : GR (G p) A}

lemma maps_constants (f : A →+* B) : Set.MapsTo f (constants A) (constants B) := by
  rintro x ⟨h, y, hy⟩
  refine ⟨?_, f y, by rw [← hy]; exact (map_pow ..).symm⟩
  rcases h with rfl|h
  · exact Or.inl (map_zero _)
  · exact Or.inr (f.toMonoidHom.isOfFinOrder h)

lemma Slice.map (h : Slice ρ u) (f : A →ₐ[k p] B) (hf : Surjective f) :
    Slice ρ (u.map f.toRingHom) where
  cont := by
    have : Continuous (fun g => ((u.map f.toRingHom) g).val) := by
      refine continuous_matrix fun i j => ?_
      exact (CNL.continuous f.toRingHom).comp
        (show Continuous fun g => u g i j from by have := h.cont; fun_prop)
    exact (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding.continuous_iff.mpr this
  red := by
    apply MonoidHom.ext
    intro g
    ext i j
    have e := congrArg (fun r : GL₂ (ResidueField A) => r i j) (DFunLike.congr_fun h.red g)
    change residue A (u g i j) = residue A (algebraMap _ _ (ρ g i j)) at e
    change residue B (f (u g i j)) = residue B (algebraMap _ _ (ρ g i j))
    rw [← f.commutes, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub]
    apply CNL.map_mem
    rwa [← residue_eq_zero_iff, map_sub, sub_eq_zero]
  det g := by
    rw [GR.map, MonoidHom.comp_apply, GeneralLinearGroup.map_det]
    change f (u g).det.val = _
    rw [h.det, f.commutes]
  dense := (CNL.dense_adjoin_image f (CNL.continuous f) hf h.dense).mono <|
    Algebra.adjoin_mono <| Set.image_subset_iff.mpr <| Set.union_subset
      (fun _ hx => Or.inl (maps_constants f.toRingHom hx))
      (by rintro _ ⟨s,rfl⟩; exact Or.inr ⟨s,rfl⟩)

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild
