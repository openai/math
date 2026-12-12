module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cover
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! Cubes presenting intersections of closed subschemes. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {ι : Type} {S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.Cube

/-- The diagram of intersections of a family of closed subschemes. -/
structure IsClosedCube (X : Cube ι ⥤ SFT S)
    (D : ι → (X.obj empty).X.IdealSheafData) : Prop where
  cartesian : IsCartesian X
  axis (i) : IsClosedImmersion (X.map (stop (one i))).hom
  ker_axis (i) : (X.map (stop (one i))).hom.ker = D i

namespace IsClosedCube

variable {X : Cube ι ⥤ SFT S} {D : ι → (X.obj empty).X.IdealSheafData}
  (h : IsClosedCube X D)
include h

theorem closed {a b} (f : a ⟶ b) : IsClosedImmersion (X.map f).hom :=
  IsCartesian.property @IsClosedImmersion (IsCartesian.comp h.cartesian (SFT.forget S))
    f (fun i _ _ => h.axis i)

theorem range_axis (i) :
    Set.range (X.map (stop (one i))).hom = (D i).support := by
  have := h.axis i
  rw [← h.ker_axis, Scheme.Hom.support_ker, IsClosed.closure_eq]
  exact (X.map (stop (one i))).hom.isClosedEmbedding.isClosed_range

theorem ker_stop (a : Cube ι) :
    (X.map (stop a)).hom.ker = ⨆ i : a.unop, D i := by
  apply le_antisymm
  · let I := ⨆ i : a.unop, D i
    have := h.axis
    let c := fun (i) (hi : i ∈ a.unop) =>
      IsClosedImmersion.lift (X.map (stop (one i))).hom I.subschemeι
        (by rw [h.ker_axis, I.ker_subschemeι]
            exact le_iSup (fun i : a.unop => D i) ⟨i, hi⟩)
    obtain ⟨f, eq, -⟩ := (IsCartesian.up (IsCartesian.comp h.cartesian (SFT.forget S))
      a I.subschemeι c (fun i _ => IsClosedImmersion.lift_fac (X.map (stop (one i))).hom _ _)).exists
    change f ≫ (X.map (stop a)).hom = I.subschemeι at eq
    exact (Scheme.Hom.le_ker_comp f _).trans (by rw [eq, I.ker_subschemeι])
  · refine iSup_le fun i => ?_
    rw [← h.ker_axis, show stop a = tooth i.2 ≫ stop _ from rfl,
      X.map_comp, SFT.comp_hom]
    exact Scheme.Hom.le_ker_comp _ _

end IsClosedCube
end OAI.NumberTheory.Transcendence.Cube

namespace AlgebraicGeometry.SFT

open Cube

variable (X : SFT S) (D : ι → X.X.IdealSheafData)

/-- Cube of intersections. -/
@[implicit_reducible] def closedCube : Cube ι ⥤ SFT S :=
  Cube.cart (fun i => X.closedImm (D i))

@[simp] lemma closedCube_empty : (X.closedCube D).obj empty = X := rfl

theorem isClosedCube : IsClosedCube (X.closedCube D) D := by
  have step (i) : (X.closedCube D).map (stop (one i)) =
      (cartOne (fun i => X.closedImm (D i)) i).hom ≫ X.closedImm (D i) :=
    (Category.comp_id _).symm.trans (cart_one_w _ _)
  refine ⟨cart_isCartesian _, fun i => ?_, fun i => ?_⟩
  · rw [step, comp_hom]
    exact inferInstanceAs (IsClosedImmersion
      ((cartOne (fun i => X.closedImm (D i)) i).hom.hom ≫ (X.closedImm (D i)).hom))
  · rw [step, comp_hom]
    exact (Scheme.Hom.ker_comp_of_isIso
      (cartOne (fun i => X.closedImm (D i)) i).hom.hom (X.closedImm (D i)).hom).trans
        (ker_closedImm ..)

end AlgebraicGeometry.SFT
