module

public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv

/-! # Points of affine SFT schemes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Sol

section
universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Algebra.FiniteType R B] {ι : R →+* C}

/-- Solution as a relative SFT point. -/
def affPt (x : Sol ι A) : (aff R A).pt (Sp.pt ι) :=
  ptEquiv ι A x

lemma affPt_val (x : Sol ι A) : x.affPt.val = x.pt := rfl

lemma affPt_bijective : Function.Bijective (affPt : Sol ι A → _) :=
  (ptEquiv ι A).bijective

lemma affPt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).affPt = (x.affPt.map σ).cast (Sp.pt_map ..) :=
  Subtype.ext (pt_map ..)

lemma affPt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).affPt = (affMap f).pt x.affPt :=
  Subtype.ext (pt_comp ..)

lemma affPt_ofEq (x : Sol ι A) {ι' : R →+* C} (e : ι = ι') :
    (x.ofEq e).affPt = x.affPt.cast (congrArg Sp.pt e) := rfl

variable {S : Type u} [CommRing S] [Algebra R S] {σ : S →+* C}

lemma affPt_restrictTensor (x : Sol σ (S ⊗[R] A)) :
    x.restrictTensor.affPt = ((affCart R S A).pt x.affPt).cast (by simp) := by
  apply Subtype.ext
  change x.restrictTensor.pt = (Sp.map _).pt x.pt
  rw [Sp.map_pt, toRingHom_pt]
  rfl

end

open Analytic
variable {R A : Type} [CommRing R] [CommRing A]
  [Algebra R A] [Algebra.FiniteType R A] {ι : R →+* ℂ}

theorem regAt_affPt {k : Reg} (x : Sol ι A) : RegAt k affPt x :=
  regAt_ptEquiv _

theorem continuous_affPt : Continuous (affPt : Sol ι A → _) :=
  (ptHomeo ι A).continuous

/-- `ptHomeo` with SFT codomain. -/
def affPtHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] : Sol ι A ≃ₜ (aff R A).pt (Sp.pt ι) :=
  ptHomeo ι A

lemma affPtHomeo_apply (x : Sol ι A) : affPtHomeo ι A x = x.affPt := rfl

@[simp] lemma affPt_affPtHomeo_symm (x : (aff R A).pt (Sp.pt ι)) :
    ((affPtHomeo ι A).symm x).affPt = x :=
  (affPtHomeo ..).apply_symm_apply _

@[simp] lemma affPtHomeo_symm_affPt (x : Sol ι A) : (affPtHomeo ι A).symm x.affPt = x :=
  (affPtHomeo ..).symm_apply_apply _

end OAI.NumberTheory.Transcendence.Sol
