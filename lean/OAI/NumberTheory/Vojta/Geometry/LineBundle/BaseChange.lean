module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-! # Positivity and base change -/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry

section Flat
open Submodule

variable {k K : Type} [CommRing k] [CommRing K] {σ : k →+* K}
  {X X₀ : Scheme.{0}} {p : X ⟶ Sp K} {p₀ : X₀ ⟶ Sp k} {b : X ⟶ X₀}
  [CompactSpace X₀] [QuasiSeparatedSpace X₀]

lemma sections_span_flat (bc : IsPullback b p p₀ (Sp.map σ)) (hσ : σ.Flat)
    (M : X₀.Line) {s : X.Raw} (h : (b.lineMap M).Reg s) :
    letI := Module.compHom X.Raw p.spCoord
    s ∈ span K (b.rawMap '' {t | M.Reg t}) := by
  let := Module.compHom X.Raw p.spCoord
  let N := (b.map𝒪.lineMap M).toMod.Sections
  let := Module.compHom N p.spSections
  let := Module.compHom M.toMod.Sections p₀.spSections
  let v : N := ⟨fun x _ => s x, Sheets.map_from_const fun _ => toMod_global.mpr h⟩
  let unwrap : N →ₗ[K] X.Raw := {
    toFun := fun u x => u x ()
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  suffices ⊤ ≤ (span K (b.rawMap '' {t | M.Reg t})).comap unwrap from this (mem_top (x := v))
  have sp := (ModSh.Map.isBC_sections_flat bc (b.map𝒪.mapLine M) hσ M.qc
    (b.map𝒪.isBC_mapLine M)).span id (by simp)
  refine sp.ge.trans (span_le.mpr ?_)
  rintro _ ⟨u, rfl⟩
  apply mem_comap.mpr
  exact subset_span ⟨fun x => u x (), toMod_global.mp (Sheets.Hom.isGlobal u), rfl⟩

lemma exists_unit_flat (bc : IsPullback b p p₀ (Sp.map σ)) (hσ : σ.Flat)
    (M : X₀.Line) {s : X.Raw} (h : (b.lineMap M).Reg s) (x : X) (hx : IsUnit (s x)) :
    ∃ t : X₀.Raw, M.Reg t ∧ IsUnit (t (b x)) := by
  let := Module.compHom X.Raw p.spCoord
  have sp := sections_span_flat bc hσ M h
  by_contra! bad
  let m := IsLocalRing.maximalIdeal (X.Os x)
  have : s x ∈ m := by
    clear hx h
    induction sp using span_induction with
    | mem _ hh =>
      obtain ⟨t, ht, rfl⟩ := hh
      exact mt (isUnit_map_iff (b.mapOs x) _).mp (bad t ht)
    | zero => exact m.zero_mem
    | add _ _ _ _ a b => exact m.add_mem a b
    | smul r _ _ a => exact m.mul_mem_left (p.spCoord r x) a
  exact this hx

lemma Eff.of_flat {M : X₀.Line} (h : Eff (b.lineMap M)) (bc : IsPullback b p p₀ (Sp.map σ))
    (hσ : σ.Flat) : Eff M :=
  let ⟨_, hs, x, hx⟩ := h
  let ⟨t, ht, hx⟩ := exists_unit_flat bc hσ M hs x hx
  ⟨t, ht, _, hx⟩

lemma QEff.of_flat {M : X₀.Line} (h : QEff (b.lineMap M)) (bc : IsPullback b p p₀ (Sp.map σ))
    (hσ : σ.Flat) : QEff M := by
  obtain ⟨n, hn, h⟩ := h
  rw [← map_pow] at h
  exact ⟨n, hn, h.of_flat bc hσ⟩

omit [CompactSpace X₀] [QuasiSeparatedSpace X₀] in
lemma Big.of_flat {M : X₀.Line} (h : Big (b.lineMap M)) (bc : IsPullback b p p₀ (Sp.map σ))
    [IsProjective p₀] [IrreducibleSpace X] [IrreducibleSpace X₀]
    (hσ : σ.Flat) : Big M := by
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple p₀
  have : IsProjective p := MorphismProperty.of_isPullback bc (by infer_instance)
  obtain ⟨_, hL⟩ := IsProjective.exists_isAmple p
  have := hL.compactSpace
  have := hL.isSeparated
  have := hH.compactSpace
  have := hH.isSeparated
  obtain ⟨n, hn, h⟩ := h.exists_eff_div (b.lineMap H)
  rw [← map_pow, ← map_div] at h
  exact (big_iff_exists_eff_div hH.big).mpr ⟨n, hn, h.of_flat bc hσ⟩

end Flat

variable {k K : Type} [Field k] [Field K] {σ : k →+* K}
  {X X₀ : Scheme.{0}} {p : X ⟶ Sp K} {p₀ : X₀ ⟶ Sp k} {b : X ⟶ X₀}

private lemma field_bc_surjective (bc : IsPullback b p p₀ (Sp.map σ)) : Surjective b :=
  MorphismProperty.of_isPullback bc.flip (by infer_instance)

lemma Big.baseChange {M : X₀.Line} (h : Big M) (bc : IsPullback b p p₀ (Sp.map σ)) :
    Big (b.lineMap M) := by
  have := field_bc_surjective bc
  have : IsAffineHom b := MorphismProperty.of_isPullback bc.flip (by infer_instance)
  exact h.pull_affine b

private lemma flat_field_map (σ : k →+* K) : σ.Flat := by
  let := σ.toAlgebra
  exact inferInstanceAs (Module.Flat k K)

lemma big_baseChange_iff (M : X₀.Line) (bc : IsPullback b p p₀ (Sp.map σ))
    [IsProjective p₀] [IrreducibleSpace X] [IrreducibleSpace X₀] :
    Big (b.lineMap M) ↔ Big M :=
  ⟨(·.of_flat bc (flat_field_map σ)), (·.baseChange bc)⟩

variable [CompactSpace X₀] [QuasiSeparatedSpace X₀]

lemma eff_baseChange_iff (M : X₀.Line) (bc : IsPullback b p p₀ (Sp.map σ)) :
    Eff (b.lineMap M) ↔ Eff M := by
  have := field_bc_surjective bc
  exact ⟨(·.of_flat bc (flat_field_map σ)), (·.pull b)⟩

lemma qEff_baseChange_iff (M : X₀.Line) (bc : IsPullback b p p₀ (Sp.map σ)) :
    QEff (b.lineMap M) ↔ QEff M := by
  have := field_bc_surjective bc
  exact ⟨(·.of_flat bc (flat_field_map σ)), (·.pull b)⟩

end OAI.NumberTheory.Vojta.Geometry
