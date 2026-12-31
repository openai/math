module

public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.Place.OfEmb
public import OAI.NumberTheory.Langlands.GaloisMap
public import Mathlib.Topology.Algebra.OpenSubgroup

import OAI.NumberTheory.Langlands.Deform.DeformGroup
import OAI.NumberTheory.Langlands.Place.Approximation

/-! # Globalize simultaneous local Galois components -/

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

public structure LocalPiece (K : Type) [Field K] where
  A : Type
  [field : NontriviallyNormedField A]
  [localFld : LocalFld A]
  f : ClosureHom K A
  dense : DenseRange f.base
  U : OpenSubgroup (AbsGal A)
  normal : U.toSubgroup.Normal

attribute [instance] LocalPiece.field LocalPiece.localFld

public noncomputable abbrev LocalPiece.place (x : LocalPiece K) :=
  Place.ofLocal x.f.base

/-- Simultaneously globalize normal components (distinct places). -/
public lemma LocalPiece.globalize {I : Type} [Finite I] (x : I → LocalPiece K)
    (hx : Function.Injective fun i => (x i).place) :
    ∃ V : OpenSubgroup (AbsGal K), V.toSubgroup.Normal ∧
      ∀ i σ, (x i).f.galMap σ ∈ V ↔ σ ∈ (x i).U := by
  apply Deform.many _ _ _ _ (fun i => (x i).normal)
  let h (i) := (x i).place.extend (x i).f.base (fun _ => (Place.abv_ofLocal ..).symm)
  have d (i) : DenseRange (h i) := (x i).dense.mono (by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, Place.extend_algebraMap _ _ _ y⟩)
  have c (i) : Continuous (h i) := (Place.isometry_extend _ _ _).continuous
  refine ((DenseRange.piMap d).comp (Place.denseRange_pi _ hx) (.piMap c)).mono ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨y, funext (fun i => (Place.extend_algebraMap _ _ _ y).symm)⟩

variable (p : ℕ) [hp : Fact p.Prime]
@[expose] public noncomputable def LocalPiece.padic (α : ClosureHom ℚ ℚ_[p])
    (U : OpenSubgroup (AbsGal ℚ_[p])) (h : U.toSubgroup.Normal) : LocalPiece ℚ where
  A := ℚ_[p]
  f := α
  dense := by
    rw [Subsingleton.elim α.base (algebraMap ℚ ℚ_[p])]
    exact Padic.denseRange_ratCast p
  U := U
  normal := h

public lemma LocalPiece.place_padic (α U h) :
    ∃ v : FinPlace ℚ, (padic p α U h).place = v.toPlace ∧ v.p.val = p := by
  obtain ⟨v,e,hv⟩ := Place.ofLocal_finite α.base
  exact ⟨v, e.symm, by rw [hv, resChar_padic]⟩

@[expose] public noncomputable def LocalPiece.totalReal : LocalPiece ℚ where
  A := ℝ
  f := ClosureHom.of (algebraMap ℚ ℝ)
  dense := Rat.denseRange_cast
  U := ⊤
  normal := inferInstanceAs (⊤ : Subgroup _).Normal

public lemma LocalPiece.place_totalReal (v : FinPlace ℚ) : totalReal.place ≠ v.toPlace := by
  intro eq
  have h := Place.abv_ofLocal (algebraMap ℚ ℝ) 2
  change totalReal.place.abv _ = _ at h
  rw [eq, ← v.toPlace.norm_algebraMap] at h
  norm_num at h
  have e := IsUltrametricDist.norm_natCast_le_one v.Comp 2
  norm_num [h] at e
end OAI.NumberTheory.Langlands
