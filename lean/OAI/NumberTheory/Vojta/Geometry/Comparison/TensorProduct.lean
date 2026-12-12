module

public import OAI.NumberTheory.Vojta.Geometry.Comparison.LineBundles
import OAI.NumberTheory.Vojta.Geometry.LineBundle.InvertibleSheaves
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-! # Bridge on line bundles: proof -/

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge
variable {X : Scheme.{0}}

private lemma sections (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x := by
  have h (t : Γ(sheaf L, U)) x hx : eval L t x hx = (X.modSec L.toMod U t x ⟨hx⟩ : X.Os x) :=
    X.modStalk_germ L.toMod U x hx t
  constructor
  · intro hs
    let z : L.toMod.Sec U := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp hs)
    refine ⟨(X.modSec L.toMod U).symm z, fun x hx => ?_⟩
    rw [h, AddEquiv.apply_symm_apply]
    rfl
  · rintro ⟨t, ht⟩
    let z := X.modSec L.toMod U t
    apply Sheets.regOn_iff_good.mpr
    have e : z.app = fun x _ => s x := by
      funext x hx
      exact (h t x hx.down).symm.trans (ht _ _)
    exact e ▸ z.good

public theorem lineMeaning : LineMeaning where
  cover N := Line.exists_iff N
  iso _ _ := Line.isomorphic_iff
  section_iff := sections
  one X := ⟨X.modUnitIso⟩
  tensor {X} L K := by
    obtain ⟨e⟩ := Line.realize_mul L K
    exact ⟨e ≪≫ (X.ringRealization.tensorComparison (X := TopSite X)
      (R' := X.sheaf) L.toMod K.toMod
      (RingSh.Realization.modSheafifyAdj (X := TopSite X) X.sheaf)).symm⟩
  unitOpen _ _ hs _ := hs.mem_unitOpen
  at_iff _ _ _ := ⟨LineBundle.RegAt.exists_regOn, by rintro ⟨U, hx, hr⟩; exact hr hx⟩
  from_unit {X} L K u h := by
    have h' := LineBundle.principal_mul_eq_iff.mpr h
    let g := LineBundle.equivOfPrincipal (L := L) (K := K) u h'
    refine ⟨X.modFunctor.mapIso g.toIso, fun x a =>
      (X.modStalk_map g.toHom x a).trans
        (LineBundle.equivOfPrincipal_apply (L := L) (K := K) u h' _ _)⟩
  to_unit {X} L K e := by
    let i : L.toMod ≅ K.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    have eq : X.modFunctor.mapIso i = e := by ext : 1; simp [i]
    rw [← eq]
    obtain ⟨u, h, E⟩ := LineBundle.exists_unit_of_equiv (L := L) (K := K)
      (ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom))
    exact ⟨u, LineBundle.principal_mul_eq_iff.mp h, fun x a =>
      (X.modStalk_map i.hom x a).trans (E x _)⟩
  pullback f L := by
    let u := f.map𝒪.mapLine L
    have : IsIso u.schemePullArrow :=
      u.isIso_schemePullArrow.mpr (f.map𝒪.isBC_mapLine L)
    refine ⟨(asIso u.schemePullArrow :), fun U s x hx => ?_⟩
    erw [u.homEquiv_schemePullArrow]
    unfold eval trivialization
    erw [Scheme.modStalk_germ, Scheme.modStalk_germ]
    rfl

end OAI.NumberTheory.Vojta.Geometry
