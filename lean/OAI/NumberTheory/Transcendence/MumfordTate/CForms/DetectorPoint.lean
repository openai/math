module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorCube
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorListen
public import OAI.NumberTheory.Transcendence.Geo.Log.SecBC

/-!
# Evaluation of global forms at points

We work over bases that are quotients of localizations of ℤ, so
every point is unambiguously over the base, and differential forms
are the same as absolute forms.

* `aff`: the family of Spec R. Chain isomorphism `adSec` from the
  absolute de Rham algebra of R to the section complex.
* `globalEval`: global forms on a scheme give absolute forms in the
  ring of any point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam

variable {K L R S : Type} [CommRing K] [CommRing L] [CommRing R] [CommRing S]

lemma QLZ.dx [QLZ K] (f : K →+* R) {P : Prelog R} (D : Diff P) (a) : D.dx (f a) = 0 := by
  have h (m : ℤ) : D.dx (f m) = 0 := by
    rw [map_intCast, show (m : R) = m • (1:R) by simp, map_zsmul, Diff.dx_one, smul_zero]
  obtain ⟨m,n,hu,e⟩ := QLZ.denom a
  have t := congrArg (fun x => D.dx (f x)) e
  rw [map_mul, Diff.dx_mul, h n, smul_zero, add_zero, h] at t
  exact ((hu.map f).smul_eq_zero).mp t

def adRel (f : K →+* R) : (ad R).cdga.Hom (rd f).cdga :=
  (Diff.allows_abs _ (Prelog.Hom.id _)).map

lemma adRel_of (f : K →+* R) (r) :
    (adRel f).f ((ad R).of r) = (rd f).of r :=
  Diff.Allows.map_of _ _

section

variable (f : K →+* R) [QLZ K]

def relAd : (rd f).cdga.Hom (ad R).cdga :=
  (show (rd f).Allows (ad R) (Prelog.Hom.id _) from
    Diff.allows_over (QLZ.dx f _)).map

lemma relAd_of (r) : (relAd f).f ((rd f).of r) = (ad R).of r :=
  Diff.Allows.map_of _ _

lemma adRel_relAd : (adRel f).comp (relAd f) = .id _ :=
  Diff.triv_hom_ext _ (by simp [relAd_of, adRel_of])

lemma relAd_adRel : (relAd f).comp (adRel f) = .id _ :=
  Diff.triv_hom_ext _ (by simp [adRel_of, relAd_of])

end

/-- The family at a point. -/
@[implicit_reducible]
def aff (f : K →+* R) : LogFam (units (Sp K)) :=
  ⟨units (Sp R), unitsMap (Sp.map f)⟩

section

variable (f : K →+* R)

def affCoord : (aff f).RingCoord ⊤ f :=
  (aff f).spCoord f (𝟙 (Sp K)) (𝟙 (Sp R))
    ((Category.comp_id (Sp.map f)).trans (Category.id_comp _).symm)

lemma affCoord_coords : (affCoord f).coords = Sp.raw := by
  change (𝟙 (Sp R) : Sp R ⟶ Sp R).spCoord = _
  ext r
  rw [Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  rfl

lemma affModel : (affCoord f).AffineModel := by
  let : IsIso (𝟙 (Sp K)) := IsIso.id _
  let : IsIso (𝟙 (Sp R)) := IsIso.id _
  exact (aff f).affineModel_spCoord f (𝟙 (Sp K)) (𝟙 (Sp R)) _ (unitsMap_strict _)

/-- Absolute forms to raw relative forms. -/
def adRaw : (ad R).cdga.Hom (aff f).raw :=
  (affCoord f).toRaw.comp (adRel f)

lemma adRaw_of (r : R) : (adRaw f).f ((ad R).of r) = (aff f).rawOf (Sp.raw r) := by
  change (affCoord f).toRaw.f ((adRel f).f _) = _
  rw [adRel_of, RingCoord.toRaw_of, affCoord_coords]

/-- Absolute forms to section complex. -/
def adSec : (ad R).cdga.cx.Hom (aff f).secCx :=
  (affCoord f).toSec.comp (adRel f).cx

lemma rawVal_adSec (i : ℤ) (x : (ad R).cdga.Piece i) :
    (aff f).rawVal i ((adSec f).f i x) = (adRaw f).f x.val := rfl

variable [QLZ K]

lemma adRaw_injective : Function.Injective (adRaw f).f := by
  intro x y e
  have e₁ : (adRel f).f x = (adRel f).f y := (affModel f).toRaw_injective e
  have e₂ : ((relAd f).comp (adRel f)).f x = ((relAd f).comp (adRel f)).f y :=
    congrArg (fun z => (relAd f).f z) e₁
  rw [relAd_adRel] at e₂
  exact e₂

lemma adSec_bijective (i : ℤ) : Function.Bijective ((adSec f).f i) := by
  have h : Function.Bijective ((adRel f).cx.f i) := by
    let e : (ad R).cdga.cx ≅ (rd f).cdga.cx := {
      hom := (adRel f).cx
      inv := (relAd f).cx
      hom_inv_id := congrArg CDGA.Hom.cx (relAd_adRel f)
      inv_hom_id := congrArg CDGA.Hom.cx (adRel_relAd f) }
    exact Cx.iso_bijective e i
  exact ((affModel f).toSec_bij i).comp h

end

section

variable (f : K →+* R) (g : L →+* S)
variable (u : units (Sp L) ⟶ units (Sp K))
variable (b : R →+* S) [QLZ K]

/-- Morphism between affine families. -/
def affMap : (aff g).Map (aff f) u :=
  ⟨unitsMap (Sp.map b), toUnits_ext (QLZ.sp_ext ..)⟩

lemma affMap_adRaw (a : (ad R).Forms) :
    (affMap f g u b).raw.f ((adRaw f).f a) =
      (adRaw g).f ((adMap b).f a) := by
  suffices (affMap f g u b).raw.comp (adRaw f) = (adRaw g).comp (adMap b)
    from congrArg (fun v => v.f a) this
  refine Diff.triv_hom_ext _ fun r => ?_
  change (affMap f g u b).raw.f ((adRaw f).f _) =
    (adRaw g).f ((allow b).map.f _)
  rw [adRaw_of, Map.raw_of, Diff.Allows.map_of, adRaw_of]
  change (aff g).rawOf ((Sp.map b).rawMap _) = _
  congr 1
  rw [← Scheme.Hom.spCoord_def, ← Category.id_comp (Sp.map b),
    Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  rfl

lemma affMap_adSec :
    (affMap f g u b).sec.comp (adSec f) = (adSec g).comp (adMap b).cx :=
  Cx.Hom.ext (fun i a => (aff g).rawVal_injective i (affMap_adRaw f g u b a.val))

end

open Geo Opposite

abbrev fam (X : SchFT K) := (ofSFT _).obj X

abbrev gforms (X : SchFT K) := (NΓ K).obj (op X)

def pointBase (X : SchFT K) (x : X.X.pt R) : K →+* R :=
  Sp.pre (x.hom ≫ X.π)

variable [QLZ K]

def pointMap (X : SchFT K) (x : X.X.pt R) (f : K →+* R) :
    (aff f).Map (fam X) (𝟙 _) :=
  ⟨unitsMap x.hom, toUnits_ext (QLZ.sp_ext ..)⟩

section
attribute [local irreducible] DiffSpace.sections space Map.space spaceScalar

/-- Pull global forms to the ring of a point. -/
def globalEval (X : SchFT K) (x : X.X.pt R) :
    (gforms X).Hom (ad R).cdga.cx :=
  ((adSec (pointBase X x)).inverse (adSec_bijective _)).comp
    (pointMap X x (pointBase X x)).sec

lemma adSec_globalEval (X : SchFT K) (x : X.X.pt R) (f : K →+* R)
    (i : ℤ) (a : (gforms X).E i) :
    (adSec f).f i ((globalEval X x).f i a) = (pointMap X x f).sec.f i a := by
  rw [QLZ.ring_ext f (pointBase X x)]
  exact Cx.Hom.f_inverse_apply _ (adSec_bijective _) _

lemma globalEval_natural [QLZ L]
    {X : SchFT K} {Y : SchFT L} {u : units (Sp L) ⟶ units (Sp K)}
    (v : (fam Y).Map (fam X) u)
    (x : X.X.pt R) (y : Y.X.pt S) (b : R →+* S)
    (hxy : v.hom.hom.pt y = x.map b)
    (i : ℤ) (a : (gforms X).E i) :
    (globalEval Y y).f i (v.sec.f i a) =
      (adMap b).cx.f i ((globalEval X x).f i a) := by
  let f := pointBase X x
  let g := pointBase Y y
  apply (adSec_bijective g i).injective
  rw [adSec_globalEval]
  have h : (v.comp (pointMap Y y g)).sec =
      ((pointMap X x f).comp (affMap f g u b)).sec :=
    Map.sec_congr (toUnits_ext (congrArg Scheme.pt.hom hxy))
  rw [Map.sec_comp, Map.sec_comp] at h
  refine (congrArg (fun m => m.f i a) h).trans ?_
  change (affMap f g u b).sec.f i ((pointMap X x f).sec.f i a) = _
  rw [← adSec_globalEval]
  exact congrArg (fun m => m.f i ((globalEval X x).f i a)) (affMap_adSec f g u b)

lemma adRaw_globalEval (X : SchFT K) (x : X.X.pt R) (f : K →+* R)
    (i : ℤ) (a : (gforms X).E i) :
    (adRaw f).f ((globalEval X x).f i a).val =
      (pointMap X x f).raw.f ((fam X).rawVal i a) := by
  rw [← rawVal_adSec, adSec_globalEval, Map.rawVal_sec]

end

lemma globalEval_smul (X : SchFT K) (x : X.X.pt R)
    (i : ℤ) (a : (gforms X).E i) (k : K) :
    ((globalEval X x).f i (k • a)).val =
      pointBase X x k • ((globalEval X x).f i a).val := by
  apply adRaw_injective (pointBase X x)
  rw [Diff.smul_def, map_mul, adRaw_of, adRaw_globalEval, adRaw_globalEval]
  have h : (fam X).rawVal i (k • a) = _ :=
    (fam X).rawVal_smul (spScalars K) k a
  rw [h, map_mul, Map.raw_of]
  suffices e :
      x.hom.rawMap (X.π.rawMap ((𝟙 (Sp K) : Sp K ⟶ Sp K).spCoord k)) =
        Sp.raw (pointBase X x k) from congrArg (fun z => (aff _).rawOf z * _) e
  have w : x.hom ≫ X.π = 𝟙 (Sp R) ≫ Sp.map (pointBase X x) := by
    rw [Category.id_comp, pointBase, Sp.map_pre]
  rw [← Scheme.Hom.comp_spCoord, Category.comp_id, ← Scheme.Hom.comp_spCoord,
    w, Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  rfl

lemma globalEval_pt_map (X : SchFT K) (x : X.X.pt R) (b : R →+* S)
    (i : ℤ) (a : (gforms X).E i) :
    ((globalEval X (x.map b)).f i a).val = (adMap b).f ((globalEval X x).f i a).val := by
  have h := globalEval_natural (X := X) (Y := X) (𝟙 (fam X)) x (x.map b) b
    (Scheme.pt.ext (Category.comp_id _)) i a
  rw [Map.sec_id] at h
  exact congrArg (fun z => z.val) h

lemma globalEval_map {X Y : SchFT K} (v : Y ⟶ X) (y : Y.X.pt R)
    (i : ℤ) (a : (gforms X).E i) :
    (globalEval Y y).f i (((NΓ K).map v.op).f i a) =
      (globalEval X (v.hom.pt y)).f i a := by
  have h := globalEval_natural (X := X) (Y := Y) ((ofSFT _).map v)
    (v.hom.pt y) y (RingHom.id R) (Scheme.pt.map_id _).symm i a
  rw [adMap_id] at h
  exact h

/-- The sequence of coefficients attached to a global form. -/
def Box.reading {n : ℕ} (B : Box n) (X : SchFT ℚ)
    (x : X.X.pt (B.R (Vertex.full n))) :
    (gforms X).E ((n:ℤ)+1) →ₗ[ℚ] (ℕ → ℚ) :=
  let e :=
    ((ad (B.R (Vertex.full n))).cdga.incl _).comp
      ((globalEval X x).f ((n:ℤ)+1))
  (AddMonoidHom.pi (fun j => (B.Rread j).comp e)).toRatLinearMap

lemma Box.reading_apply {n : ℕ} (B : Box n) (X : SchFT ℚ) (x) (a) (j) :
    B.reading X x a j = B.Rread j ((globalEval X x).f _ a).val := rfl

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
