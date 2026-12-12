module

import Mathlib.AlgebraicGeometry.Morphisms.Affine

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeHol
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraization and conjugation of holomorphic code sections

Over ℂ a holomorphic section on a smooth projective scheme with
affine coefficients can be algebraized, by Chow applied with
target the representing scheme. We also give a way to conjugate
(by arbitrary field automorphisms) holomorphic lifts, via
conjugating algebraized maps.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {k : Type} [Field k]
variable [AlgebraizeMap]

local notation "ic" => Sp.pt (RingHom.id ℂ)

lemma algebraize_map {X Y : SFT (Sp ℂ)}
    [Smooth X.π] [IsProjective X.π] [IsQuasiProjective Y.π]
    {u : X.pt ic → Y.pt ic} (hu : ∀ x, HolAt u x) :
    ∃ f : X ⟶ Y, ∀ x, f.pt x = u x := by
  obtain ⟨f,hf,e⟩ := AlgebraizeMap.exists_complex u hu
  exact ⟨⟨f,hf⟩, congrFun e⟩

lemma hol_conjugation {X Y : SFT (Sp k)}
    [Smooth X.π] [IsProjective X.π] [IsQuasiProjective Y.π]
    {s s' : (Sp k).pt ℂ} {u : X.pt s → Y.pt s} (hu : ∀ x, HolAt u x)
    (τ : ℂ →+* ℂ) (h : s.map τ = s') :
    ∃ u' : X.pt s' → Y.pt s', (∀ x, HolAt u' x) ∧
      ∀ x, u' (transferPt X τ h x) = transferPt Y τ h (u x) := by
  have e₀ := s.pt_hom_id
  have e₁ : s.hom.pt ((ic).map τ) = s' := by rw [Scheme.pt.pt_map,e₀,h]
  let B (Z : SFT (Sp k)) := Z.baseChange s.hom
  let a (Z : SFT (Sp k)) : SFT.Cart s.hom (B Z) Z := Z.cart _
  have : Smooth (B X).π := MorphismProperty.of_isPullback (a X).pb inferInstance
  have : IsProjective (B X).π := MorphismProperty.of_isPullback (a X).pb inferInstance
  have : IsQuasiProjective (B Y).π := MorphismProperty.of_isPullback (a Y).pb inferInstance
  let l (Z : SFT (Sp k)) : (B Z).pt ic ≃ₜ Z.pt s := (a Z).pb.anHomeomorph e₀
  let l' (Z : SFT (Sp k)) : (B Z).pt ((ic).map τ) ≃ₜ Z.pt s' := (a Z).pb.anHomeomorph e₁
  have comm (Z : SFT (Sp k)) (z : (B Z).pt ic) :
      l' Z (z.map τ) = transferPt Z τ h (l Z z) :=
    Subtype.ext (Scheme.pt.pt_map (a Z).hom _ _)
  have hl (x) : HolAt (fun z => (l Y).symm (u (l X z))) x :=
    ((a Y).pb.regAt_anHomeomorph_symm e₀ _).comp
      ((hu _).comp ((a X).pb.regAt_anHomeomorph e₀ _))
  obtain ⟨f,hf⟩ := algebraize_map hl
  refine ⟨fun x => l' Y (f.pt ((l' X).symm x)), ?_, ?_⟩
  · exact fun x => ((a Y).pb.regAt_anHomeomorph e₁ _).comp
      ((f.regAt_pt _).comp ((a X).pb.regAt_anHomeomorph_symm e₁ _))
  · intro x
    obtain ⟨z,rfl⟩ := (l X).surjective x
    beta_reduce
    rw [← comm, Homeomorph.symm_apply_apply, SFT.Hom.pt_map, comm, hf,
      Homeomorph.apply_symm_apply]

omit [AlgebraizeMap] in
lemma Torsor.qp {X : SFT (Sp k)} [IsQuasiProjective X.π] {G : AGp (Sp k)}
    [IsAffine G.alg.X] (T : G.Torsor X) : IsQuasiProjective T.E.π := by
  let : IsZariskiLocalAtTarget (@IsAffineHom.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have := T.local_property @IsAffineHom (by infer_instance)
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple X.π
  exact (hL.pull_affine T.p.hom).isQuasiProjective T.E.π

namespace Code

/-- Chow for code sections. -/
lemma ZLT.algebraize {X : SFT (Sp ℂ)} [Smooth X.π] [IsProjective X.π]
    {G : AGp (Sp ℂ)} [IsAffine G.alg.X] {c : G.Code X} (hc : c.ZLT)
    {a : X.pt ic → G.pt ic} (ha : ∀ x, c.HolLift id a x) :
    ∃ b : G.Cochain X, b.d = c ∧ ∀ x, b.val x = a x := by
  obtain ⟨T,⟨r⟩⟩ := hc.exists_rep
  have := IsProjective.isQuasiProjective X.π
  have := T.qp
  obtain ⟨f,hf⟩ := algebraize_map fun x => r.holLift_iff.mp (ha x)
  have := Smooth.isReduced X.π
  have w : f ≫ T.p = 𝟙 _ := SFT.Hom.ext_geom ic (by simp [hf])
  exact ⟨r.t.pull f, by simpa using r.section_pull f w, by simp [hf]⟩

lemma ZLT.conjugate {X Y : SFT (Sp k)}
    [Smooth X.π] [IsProjective X.π] [IsQuasiProjective Y.π]
    {G : AGp (Sp k)} [IsAffine G.alg.X] {c : G.Code Y} (hc : c.ZLT)
    {s s' : (Sp k).pt ℂ}
    {y : X.pt s → Y.pt s} {a : X.pt s → G.pt s}
    (ha : ∀ x, c.HolLift y a x) (τ : ℂ →+* ℂ) (h : s.map τ = s') :
    ∃ y' a', (∀ x, c.HolLift y' a' x) ∧
      (∀ x, y' (transferPt X τ h x) = transferPt Y τ h (y x)) ∧
      (∀ x, a' (transferPt X τ h x) = c.val τ h (y x) + G.map τ h (a x)) := by
  obtain ⟨T,⟨r⟩⟩ := hc.exists_rep
  have := T.qp
  obtain ⟨u,hu,e⟩ := hol_conjugation (fun x => r.holLift_iff.mp (ha x)) τ h
  exact ⟨_,_, fun x => r.holLift (hu x), by simp [e], by simp [e,r.move]⟩

end Code

end OAI.NumberTheory.Transcendence.AGp
