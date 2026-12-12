module

public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct

/-! # Stalk coordinates and their base change to a local ring -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {M : X.Modules}

lemma value_coord (b : StalkCoordinates M) {U : X.Opens} (s : Γ(M, U))
    {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (hx : x.support ∈ U) :
    value b s x.hom hx = x.eval (rawCoord b s) := by
  erw [Scheme.pt.eval_def, rawCoord, dite_eq_left hx]
  rfl

open OAI.NumberTheory.Transcendence.LineBundle in
/-- Changing a presentation by a unit realizes any prescribed family of stalk coordinates. -/
theorem present_coords (h : IsLine M) (b : StalkCoordinates M) :
    ∃ (L : X.Line) (e : M ≅ sheaf L), coord e = b := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  choose v hv h using fun x => change_basis (coord e x) (b x)
  have hv' : IsUnit (v : X.Raw) := Pi.isUnit_iff.mpr hv
  let u := hv'.unit
  let L' := principal X.𝒪 u * L
  obtain ⟨t, ht⟩ := Geometry.lineMeaning.from_unit L L' u (principal_mul_eq_iff.mp rfl)
  refine ⟨_, e ≪≫ t, ?_⟩
  funext x
  ext a
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq a
  change coord (e ≪≫ t) x (germ M s x hx) = b x (germ M s x hx)
  rw [h, coord_eq, coord_eq]
  exact eval_mul t u ht _ _ _

open TensorProduct.AlgebraTensorModule in
theorem fibreFacts (b : StalkCoordinates M)
    {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) :
    FibreFacts b x where
  coordinates := by
    let := (Scheme.stalkClosedPointTo x).hom.toAlgebra
    refine ⟨(TensorProduct.AlgebraTensorModule.congr (.refl R R) (b _)).trans
      (TensorProduct.AlgebraTensorModule.rid _ _ _), fun r a => ?_⟩
    rw [LinearEquiv.trans_apply, congr_tmul, rid_tmul, Algebra.smul_def, mul_comm]
    rfl
  unit s h g := ((generates_iff b _ _ _).mp g).map (Scheme.stalkClosedPointTo x).hom
  natural i _ _ s h := by
    let p : X.pt R := ⟨x⟩
    change ∃ h', value b s (p.map i).hom h' = i (value b s p.hom h)
    refine ⟨?_, ?_⟩
    · change (p.map i).support ∈ _
      rw [p.support_map]
      exact h
    erw [value_coord, value_coord, p.eval_map]

end OAI.NumberTheory.Vojta.Comparison
