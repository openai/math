module

public import OAI.NumberTheory.Transcendence.Curves.Scheme.Paths
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Curves.SolMaps
import Mathlib.Topology.Subpath
import OAI.NumberTheory.Transcendence.Curves.Algebra

/-! # Restricting paths to a component -/

public section

open CategoryTheory AlgebraicGeometry SFT Topology Set
open scoped unitInterval

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {p : (Sp k).pt ℂ}
variable {X Y : SchFT k}

lemma Hom.ratPt_mem_range_of_ratMap (j : Y ⟶ X) [IsOpenImmersion j.hom] {x : X.ratPt}
    (h : X.ratMap p x ∈ range j.pt) : x ∈ range j.pt := by
  rw [j.mem_range_analytic_pt, val_ratMap, Scheme.pt.support_map] at h
  obtain ⟨y, hy⟩ := (Scheme.pt.mem_range_pt_iff j.hom x.val).mpr h
  exact ⟨⟨y, by rw [← j.pt_over y, hy]; exact x.property⟩, Subtype.ext hy⟩

lemma Hom.lift_ratPath (j : Y ⟶ X) [IsOpenImmersion j.hom] {x y : X.ratPt}
    (γ : Path (X.ratMap p x) (X.ratMap p y)) (h : range γ ⊆ range j.pt) :
    ∃ a b : Y.ratPt, ∃ δ : Path (Y.ratMap p a) (Y.ratMap p b),
      j.pt a = x ∧ j.pt b = y ∧ ∀ t, j.pt (δ t) = γ t := by
  obtain ⟨a,rfl⟩ := j.ratPt_mem_range_of_ratMap (h ⟨0, γ.source⟩)
  obtain ⟨b,rfl⟩ := j.ratPt_mem_range_of_ratMap (h ⟨1, γ.target⟩)
  choose f hf using range_subset_iff.mp h
  have he := j.isEmbedding_pt p
  refine ⟨a, b, ⟨⟨f, ?_⟩, ?_, ?_⟩, rfl, rfl, hf⟩
  · exact he.continuous_iff.mpr (γ.continuous.congr (fun t => (hf t).symm))
  · exact he.injective (show j.pt (f 0) = _ by rw [hf, γ.source, pt_ratMap])
  · exact he.injective (show j.pt (f 1) = _ by rw [hf, γ.target, pt_ratMap])

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {ι : k →+* ℂ}

/-- Conversion from affine rational endpoints. -/
lemma Sol.affPt_ratMap {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (a : Sol (.id k) A) :
    (aff k A).ratMap (Sp.pt ι) a.affPt = (a.map ι : Sol ι A).affPt :=
  (ratMap_sp ..).trans (Sol.affPt_map ..).symm

namespace Curves

variable {X Y : SchFT k}

variable [CurveComponents] [CharZero k] [IsAlgClosed k]

/-- Cutting out one analytic component of a smooth affine curve. -/
lemma exists_aff_component [IsAffine Y.X] [Smooth Y.π] (hd : ∀ x, Y.π.rdim x = 1)
    (x : Y.pt (Sp.pt ι)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A)
      (j : aff k A ⟶ Y), IsOpenImmersion j.hom ∧
      pathComponent x = range j.pt ∧ PathConnectedSpace (Sol ι A) := by
  obtain ⟨B, _, _, _, ⟨e⟩⟩ := exists_aff_curve Y hd
  let g : Y.pt (Sp.pt ι) ≃ₜ (aff k B).pt (Sp.pt ι) := {
    toFun := e.hom.pt
    invFun := e.inv.pt
    left_inv := hom_inv_pt e
    right_inv := inv_hom_pt e
    continuous_toFun := e.hom.continuous_pt _
    continuous_invFun := e.inv.continuous_pt _
  }
  let h := (Sol.affPtHomeo ι B).trans g.symm
  obtain ⟨r, _, hr⟩ := CurveComponents.cut (h.symm x)
  let A := Localization.Away r
  let a := IsScalarTower.toAlgHom k B A
  let j := affMap a ≫ e.inv
  have hj (s : Sol ι A) : j.pt s.affPt = h (s.restrict B) := by
    rw [pt_comp, ← Sol.affPt_comp]; rfl
  refine ⟨A, _, _, inferInstance, j, ?_, ?_, ?_⟩
  · have : IsOpenImmersion (affMap a).hom := .of_isLocalization r
    rw [comp_hom]
    infer_instance
  · ext y
    rw [mem_pathComponent_iff]
    constructor
    · rintro ⟨p⟩
      have hn := (hr _).mpr ⟨p.map h.symm.continuous⟩
      refine ⟨((h.symm y).liftAway A r (isUnit_iff_ne_zero.mpr hn)).affPt, ?_⟩
      rw [hj, Sol.restrict_liftAway, h.apply_symm_apply]
    · rintro ⟨z,rfl⟩
      obtain ⟨s,rfl⟩ := Sol.affPt_bijective.surjective z
      obtain ⟨p⟩ := (hr _).mp (s.restrict_isUnit r).ne_zero
      exact ⟨(p.map h.continuous).cast (h.apply_symm_apply x).symm (hj s)⟩
  · rw [pathConnectedSpace_iff_univ,
      (Sol.isOpenEmbedding_restrict_away (ι := ι) A r).isInducing.isPathConnected_iff,
      image_univ, Sol.range_restrict_away r,
      show {s : Sol ι B | IsUnit (s r)} = pathComponent (h.symm x) from
        Set.ext fun s => isUnit_iff_ne_zero.trans (hr s)]
    exact isPathConnected_pathComponent

lemma ViaCurve.of_lift {x y : X.ratPt} {p : Path (X.ratMap (Sp.pt ι) x) (X.ratMap (Sp.pt ι) y)}
    [IsAffine Y.X] [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1) (f : Y ⟶ X)
    {a b : Y.ratPt} (hne : a ≠ b)
    (δ : Path (Y.ratMap (Sp.pt ι) a) (Y.ratMap (Sp.pt ι) b))
    (h : ∀ t, f.pt (δ t) = p t) :
    ViaCurve ι (.mk p) := by
  obtain ⟨A, _, _, _, j, _, hj, hc⟩ := exists_aff_component hd (Y.ratMap (Sp.pt ι) a)
  have hδ : range δ ⊆ range j.pt := by
    rintro _ ⟨t, rfl⟩
    rw [← hj, mem_pathComponent_iff]
    exact ⟨(δ.subpath 0 t).cast δ.source.symm rfl⟩
  obtain ⟨a,b,ε,rfl,rfl,hε⟩ := j.lift_ratPath δ hδ
  obtain ⟨a,rfl⟩ := Sol.affPt_bijective.surjective a
  obtain ⟨b,rfl⟩ := Sol.affPt_bijective.surjective b
  refine ⟨A, _, _, inferInstance, j ≫ f, a, b,
    (ε.map (Sol.affPtHomeo ι A).symm.continuous).cast ?_ ?_,
    p, hc, fun e => hne (by rw [e]), ?_, ?_, rfl, ?_⟩
  · rw [a.affPt_ratMap, Sol.affPtHomeo_symm_affPt]
  · rw [b.affPt_ratMap, Sol.affPtHomeo_symm_affPt]
  · apply X.ratMap_injective (Sp.pt ι)
    simpa only [pt_comp, δ.source, p.source, pt_ratMap] using h 0
  · apply X.ratMap_injective (Sp.pt ι)
    simpa only [pt_comp, δ.target, p.target, pt_ratMap] using h 1
  · intro t
    change (j ≫ f).pt ((Sol.affPtHomeo ι A).symm (ε t)).affPt = _
    rw [pt_comp, Sol.affPt_affPtHomeo_symm, hε, h]

end Curves
end OAI.NumberTheory.Transcendence
