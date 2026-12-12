module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeChow
import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraization over subfields

Chow plus Galois descent algebraizes Galois-equivariant holomorphic maps.
For holomorphic sections of codes, this is applied with target
the representing torsor.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

lemma reverse_move {R S : Type} [CommRing R] [CommRing S] {B : Scheme.{0}}
    {s : B.pt R} {t : B.pt S} (σ : R ≃+* S)
    (e : s.map σ.toRingHom = t) : t.map σ.symm.toRingHom = s := by
  rw [← e,s.map_map]
  have h : σ.symm.toRingHom.comp σ.toRingHom = .id R := RingHom.ext (σ.symm_apply_apply ·)
  rw [h,s.map_id]

lemma transfer_surjective {R S : Type} [CommRing R] [CommRing S] {B : Scheme.{0}}
    (X : SFT B) {s : B.pt R} {t : B.pt S} (σ : R ≃+* S)
    (e : s.map σ.toRingHom = t) :
    Function.Surjective (transferPt X _ e) :=
  fun y => ⟨transferPt X _ (reverse_move σ e) y,
    Subtype.ext (reverse_move σ.symm (s := y.val) rfl)⟩

variable {k : Type} [Field k] [AlgebraizeMap]

local notation "ic" => Sp.pt (RingHom.id ℂ)

lemma algebraize_galois {X Y : SFT (Sp k)}
    [Smooth X.π] [IsProjective X.π] [IsQuasiProjective Y.π]
    {s : (Sp k).pt ℂ} {u : X.pt s → Y.pt s} (hu : ∀ x, HolAt u x)
    (gal : ∀ (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s) (x),
      u (transferPt X _ e x) = transferPt Y _ e (u x)) :
    ∃ f : X ⟶ Y, ∀ x, f.pt x = u x := by
  let := s.toRingHom.toAlgebra
  have : CharZero k := RingHom.charZero s.toRingHom
  let β := Sp.map (algebraMap k ℂ)
  have bs : β = s.hom := congrArg Scheme.pt.hom (Sp.pt_toRingHom s)
  have e₀ : β.pt ic = s := by rw [bs,s.pt_hom_id]
  let B (Z : SFT (Sp k)) := Z.baseChange β
  let a (Z : SFT (Sp k)) : SFT.Cart β (B Z) Z := Z.cart _
  have : Smooth (B X).π := MorphismProperty.of_isPullback (a X).pb inferInstance
  have : IsProjective (B X).π := MorphismProperty.of_isPullback (a X).pb inferInstance
  have : IsQuasiProjective (B Y).π := MorphismProperty.of_isPullback (a Y).pb inferInstance
  let l (Z : SFT (Sp k)) : (B Z).pt ic ≃ₜ Z.pt s := (a Z).pb.anHomeomorph e₀
  have hl (x) : HolAt (fun z => (l Y).symm (u (l X z))) x :=
    ((a Y).pb.regAt_anHomeomorph_symm e₀ _).comp
      ((hu _).comp ((a X).pb.regAt_anHomeomorph e₀ _))
  obtain ⟨f,hf⟩ := algebraize_map hl
  have val (x : (B X).pt ic) :
      (f.hom ≫ (a Y).hom).pt x.val = (u (l X x)).val := by
    rw [Scheme.pt.pt_comp]
    exact congrArg Subtype.val (show l Y (f.pt x) = _ by simp [hf])
  suffices ∃ g, (a X).Comm (a Y) f g by
    obtain ⟨g,w⟩ := this
    refine ⟨g,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := (l X).surjective x
    apply Subtype.ext
    rw [← val,w.eq,Scheme.pt.pt_comp]
    rfl
  apply (a X).exists_comm_galois (a Y)
  intro σ
  let ρ := σ.toRingEquiv
  let j := Sp.map ρ.toRingHom
  have jj : j ≫ β = β := by
    unfold j β
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext σ.commutes)
  have e : s.map ρ.toRingHom = s :=
    Scheme.pt.ext (by change j ≫ s.hom = s.hom; rw [← bs,jj])
  obtain ⟨g,hg,hj⟩ := (a X).pb.exists_lift (a X).hom ((B X).π ≫ j) (by
    rw [Category.assoc,jj,(a X).pb.w])
  refine ⟨g,hg,hj,?_⟩
  have := Smooth.isReduced (B X).π
  refine Scheme.Hom.ext_geom Y.π ?_ (B X).π ic ?_
  · simp only [Category.assoc,(a Y).pb.w,f.over_assoc]
    rw [← Category.assoc,hj,Category.assoc,jj]
  intro x
  have gx : (B X).π.pt (g.pt x.val) = (ic).map ρ.toRingHom := by
    rw [← Scheme.pt.pt_comp,hj,Scheme.pt.pt_comp,x.property]
    apply Scheme.pt.ext
    change Sp.map _ ≫ j = j ≫ Sp.map _
    rw [Sp.map_id,Category.id_comp,Category.comp_id]
  obtain ⟨z,hz⟩ := transfer_surjective (B X) ρ rfl ⟨_,gx⟩
  have hz : z.val.map ρ.toRingHom = g.pt x.val := congrArg Subtype.val hz
  have hz' : transferPt X _ e (l X z) = l X x := by
    apply Subtype.ext
    change ((a X).hom.pt z.val).map _ = (a X).hom.pt x.val
    rw [← Scheme.pt.pt_map,hz,← Scheme.pt.pt_comp,hg]
  rw [Scheme.pt.pt_comp,← hz,Scheme.pt.pt_map,val,val,← hz',gal]
  rfl

lemma Code.ZLT.algebraize_galois {X : SFT (Sp k)} [Smooth X.π] [IsProjective X.π]
    {G : AGp (Sp k)} [IsAffine G.alg.X] {c : G.Code X} (hc : c.ZLT)
    {s : (Sp k).pt ℂ} {a : X.pt s → G.pt s} (ha : ∀ x, c.HolLift id a x)
    (gal : ∀ (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s) (x),
      a (transferPt X _ e x) = c.val _ e x + G.map _ e (a x)) :
    ∃ b : G.Cochain X, b.d = c ∧ ∀ x, b.val x = a x := by
  obtain ⟨T,⟨r⟩⟩ := hc.exists_rep
  have := IsProjective.isQuasiProjective X.π
  have := T.qp
  obtain ⟨f,hf⟩ := AGp.algebraize_galois (fun x => r.holLift_iff.mp (ha x))
    (fun σ e x => by simp only [r.transfer_pt,id_eq,gal])
  have := Smooth.isReduced X.π
  have w : f ≫ T.p = 𝟙 _ := SFT.Hom.ext_geom s (by simp [hf])
  exact ⟨r.t.pull f, by simpa using r.section_pull f w, by simp [hf]⟩

end OAI.NumberTheory.Transcendence.AGp
