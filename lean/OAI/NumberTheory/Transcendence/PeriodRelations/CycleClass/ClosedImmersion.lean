module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Products
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity

/-!
# Closed immersion geometry
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open SFT Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]

lemma reduced_ker [AlgebraicGeometry.IsReduced Y] :
    AlgebraicGeometry.IsReduced i.ker.subscheme :=
  Smooth.isReduced (inv i.toImage)

lemma point_ker [AlgebraicGeometry.IsReduced Y] {y : Y} (g : GenPt y) :
    pointIdeal (i y) = i.ker := by
  have := reduced_ker i
  refine Eq.trans (congrArg vanishingIdeal ?_) (vanishingIdeal_support_of_reduced _)
  apply SetLike.coe_injective
  simpa [Set.image_univ, i.support_ker] using
    (show closure _ = _ from g.image i.continuous)

end

variable {k : Type}

section

variable [CommRing k] {X Y : SchFT k}

lemma property_ker (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (i : Y ⟶ X) [IsClosedImmersion i.hom] (h : P Y.π) :
    P (i.hom.ker.subschemeι ≫ X.π) := by
  change P (i.hom.imageι ≫ X.π)
  rwa [← P.cancel_left_of_respectsIso i.hom.toImage,
    Hom.toImage_imageι_assoc, i.over]

lemma dim_ker {d} (i : Y ⟶ X) [IsClosedImmersion i.hom]
    (hd : SmoothOfRelativeDimension d Y.π) :
    SmoothOfRelativeDimension d (i.hom.ker.subschemeι ≫ X.π) := by
  change SmoothOfRelativeDimension d (i.hom.imageι ≫ X.π)
  have h : SmoothOfRelativeDimension (0 + d) (inv i.hom.toImage ≫ Y.π) := inferInstance
  rwa [Nat.zero_add, ← i.over, ← Hom.toImage_imageι_assoc i.hom, IsIso.inv_hom_id_assoc] at h

end

variable [Field k] {X Y : SchFT k}

lemma SP.reduced (hx : SP X) : AlgebraicGeometry.IsReduced X.X := by
  have := hx.1; exact Smooth.isReduced X.π

lemma point_ker_sect (s : Sect X) :
    pointIdeal (s.hom (basePt k)) = s.hom.ker := by
  have := (base_pc k).sp.reduced
  have := sect_closed s
  exact point_ker _ (basePt_gen k)

/-! ## Fundamental cycles of smooth closed subschemes -/

abbrev MaxPt (X : SchFT k) := {x : X.X // IsMax x}

instance (X : SchFT k) : Finite (MaxPt X) := by
  change Finite ↥({x : X.X | IsMax x} : Set X.X)
  refine (finite_maximal_points (X := X) ⊤).subset ?_
  exact fun x hx => ⟨trivial,fun _ _ w => (show IsMax x from hx) w⟩

variable {d r : ℕ} (dx : SmoothOfRelativeDimension (d+r) X.π)
variable (dy : SmoothOfRelativeDimension d Y.π)
variable (i : Y ⟶ X) [IsClosedImmersion i.hom]
include dx dy

lemma cod_emb (y : Y.X) : cod X (i.hom y) = cod Y y + r := by
  have e : dimZ X (i.hom y) = dimZ Y y := by
    unfold dimZ; rw [X.π.height_eq_of_isPreimmersion]
  have := dimension_eq dx (i.hom y)
  have := dimension_eq dy y
  omega

lemma codim_ker : X.CodimGE r i.hom.ker.support := by
  intro x hx
  obtain ⟨y,rfl⟩ := (i.hom.mem_support_ker _).mp hx
  rw [coheight_eq X, cod_emb dx dy i]
  exact_mod_cast Nat.le_add_left ..

lemma coheight_emb {y : Y.X} (hy : IsMax y) : Order.coheight (i.hom y) = r := by
  rw [coheight_eq X, cod_emb dx dy i, Nat.cast_add, ← coheight_eq Y,
    Order.coheight_eq_zero.mpr hy, zero_add]

lemma fundamental_ker [Fintype (MaxPt Y)] :
    X.fundamental r i.hom.ker =
      ∑ y : MaxPt Y, Cycles.prime _ (coheight_emb dx dy i y.property) := by
  have : Smooth Y.π := SmoothOfRelativeDimension.smooth d _
  have := Smooth.isReduced Y.π
  have := reduced_ker i.hom
  refine Cycles.ext fun x => ?_
  rw [← cycleCoeff_apply X r x (∑ _, _), map_sum]
  simp only [cycleCoeff_apply, Cycles.coeff_prime]
  rw [fundamental_coeff]
  split
  · next h =>
      obtain ⟨y,rfl⟩ := (i.hom.mem_support_ker _).mp h.2.1
      have hy := (i.hom.maximal_support_ker _).mp h.2
      rw [Finset.sum_eq_single_of_mem (⟨y,hy⟩ : MaxPt Y) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
        rw [← colength, colength_eq_one h.2]
        rfl
      · intro z _ hz; rw [ite_eq_right]
        exact fun e => hz (Subtype.ext (i.hom.isClosedEmbedding.injective e.symm))
  · next h =>
      refine (Finset.sum_eq_zero fun y _ => ite_eq_right ?_).symm
      rintro rfl
      exact h ⟨coheight_emb dx dy i y.property, (i.hom.maximal_support_ker _).mpr y.property⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
