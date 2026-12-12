module

public import OAI.NumberTheory.Transcendence.Geo.Log.RawForms
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Deep.Frob.LocOmega
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-!
# Ordinary forms in affine coordinates

Given coordinates `B → 𝒪(U)` constant for d on a base A, i.e.
a `RingCoord` over `A → B`, map the ring de Rham algebra to sections
of forms on U. In the affine strict setup, prove bijectivity;
thus also quasi-coherence of ordinary forms.

Everything is over general rings and schemes. "Ordinary" includes
relative log forms for strict morphisms (in particular usual forms
via trivial logs). The maps themselves work even into general log forms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace DiffSh

variable {S : Site} {R : RingSh S} {P : PrelogSh R} (D : DiffSh P)

/-- Total forms as a module. -/
@[implicit_reducible]
def formTotal : ModSh R where
  stalk p := (D.stalk p).Forms
  sheets := D.cdga.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul k

end DiffSh

namespace ModSh

variable {S : Site} {R : RingSh S} (M : ModSh R)
  {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
  {U : S.Obj} (φ : A →+* R.Sec U)

/-- Define a semilinear map into sections stalkwise. -/
def intoSec
    (f : (p : S.pt) → (x : S.ptOver U p) → D →ₛₗ[(R.germ U p x).comp φ] M p)
    (h : ∀ a, M.sheets.Good (fun p x => f p x a)) :
    D →ₛₗ[φ] M.Sec U where
  toFun a := M.sheets.mkSec _ (h a)
  map_add' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => map_add (f p x) ..)
  map_smul' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => (f p x).map_smulₛₗ ..)

lemma intoSec_apply (f) (h) (a : D) (p x) :
    M.intoSec φ f h a p x = f p x a := rfl

end ModSh

namespace LogFam

variable {S : LogSch} {A B : Type} [CommRing A] [CommRing B]

abbrev rd (f : A →+* B) := Diff.over (Prelog.triv B) f

@[ext]
structure RingCoord (X : LogFam S) (U : X.X.Opens) (f : A →+* B) where
  ring : B →+* X.X.𝒪.Sec U
  const (a : A) (p : X.X) (hp) :
    (X.diff.stalk p).dx (ring (f a) p hp) = 0

namespace RingCoord

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B}
variable (c : X.RingCoord U f)

def stalk (p : X.X) (hp : (TopSite X.X).ptOver U p) : B →+* X.X.Os p :=
  (X.X.𝒪.germ U p hp).comp c.ring

lemma stalk_apply (p hp) (b : B) : c.stalk p hp b = c.ring b p hp := rfl

lemma allows (p hp) :
    (rd f).Allows (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp)) :=
  Diff.allows_over (fun a => c.const a p hp)

lemma good (x : (rd f).Forms) :
    X.diff.cdga.sheets.Good (fun p hp => (c.allows p hp).map.f x) := by
  induction x using Diff.forms_induction with
  | of b => simp only [Diff.Allows.map_of]; exact X.diff.map_of (c.ring b).good
  | Dx b => simp only [Diff.Allows.map_Dx]; exact X.diff.map_Dx (c.ring b).good
  | Dlog m =>
    have : (rd f).Dlog m = 0 := ((rd f).Dlog_eq_zero m).mpr (Diff.triv_dlog ..)
    simp only [this, map_zero]
    exact Sheets.good_zero _ _
  | mul _ _ hx hy => simp only [map_mul]; exact hx.mul hy
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

def secForms : (rd f).Forms →ₛₗ[c.ring] X.diff.formTotal.Sec U :=
  X.diff.formTotal.intoSec c.ring
    (fun p hp =>
      { toFun := fun x => (c.allows p hp).map.f x
        map_add' := fun x y => map_add (c.allows p hp).map.f x y
        map_smul' := (c.allows p hp).map_smul })
    c.good

def secPiece (i : ℤ) : (rd f).cdga.Piece i →ₛₗ[c.ring] (X.diff.piece i).Sec U :=
  (X.diff.piece i).intoSec c.ring (fun p hp => (c.allows p hp).pieceMap i)
    (fun x => c.good x.val)

def secOmega : (rd f).Omega →ₛₗ[c.ring] X.diff.omega.Sec U :=
  X.diff.omega.intoSec c.ring (fun p hp => (c.allows p hp).omegaMap)
    (fun x => (c.good ((rd f).ι x)).congr (fun p hp => (c.allows p hp).map_ι x))

lemma secForms_apply (x) (p hp) :
    c.secForms x p hp = (c.allows p hp).map.f x := rfl

lemma secPiece_apply (i : ℤ) (x) (p hp) :
    c.secPiece i x p hp = (c.allows p hp).pieceMap i x := rfl

lemma secOmega_apply (x) (p hp) :
    c.secOmega x p hp = (c.allows p hp).omegaMap x := rfl

def IsModel : Prop :=
  ∀ p hp, (rd f).OmegaBC (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp))

structure AffineModel : Prop where
  model : c.IsModel
  affine : IsAffineOpen U
  bij : Function.Bijective c.ring

variable {c}

lemma IsModel.forms (h : c.IsModel) :
    X.diff.formTotal.Models U c.ring c.secForms :=
  ⟨fun p hp => (h p hp).forms⟩

lemma IsModel.piece (h : c.IsModel) (i : ℤ) :
    (X.diff.piece i).Models U c.ring (c.secPiece i) :=
  ⟨fun p hp => (h p hp).piece i⟩

lemma IsModel.omega (h : c.IsModel) :
    X.diff.omega.Models U c.ring c.secOmega :=
  ⟨fun p hp => (h p hp).bc⟩

lemma AffineModel.secForms_bij (h : c.AffineModel) :
    Function.Bijective c.secForms :=
  (h.model.forms.isBC h.affine.affineData).bijective h.bij

lemma AffineModel.secPiece_bij (h : c.AffineModel) (i : ℤ) :
    Function.Bijective (c.secPiece i) :=
  ((h.model.piece i).isBC h.affine.affineData).bijective h.bij

lemma AffineModel.secOmega_bij (h : c.AffineModel) :
    Function.Bijective c.secOmega :=
  (h.model.omega.isBC h.affine.affineData).bijective h.bij

end RingCoord

/-- Terms of section complex as sections. -/
def termSec (X : LogFam S) (i : ℤ) : X.secCx.E i ≃+ (X.diff.piece i).Sec ⊤ where
  toFun x := (X.diff.piece i).sheets.mkSec _ (x.isGlobal _)
  invFun s := (X.diff.piece i).sheets.mkGlobal (fun p => s p ⟨trivial⟩)
    (Sheets.regOn_univ.mp (Sheets.Good.regOn (U := ⊤) s.good))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma termSec_apply (X : LogFam S) (i : ℤ) (x) (p hp) :
    X.termSec i x p hp = x.app p () := rfl

namespace RingCoord

variable {X : LogFam S} {f : A →+* B} (c : X.RingCoord ⊤ f)

def toRaw : (rd f).cdga.Hom X.raw :=
  CDGA.toFamily (fun p => (c.allows p ⟨trivial⟩).map)

def coords : B →+* X.X.Raw :=
  RingHom.pi (fun p => c.stalk p ⟨trivial⟩)

lemma toRaw_of (b : B) : c.toRaw.f ((rd f).of b) = X.rawOf (c.coords b) :=
  funext fun p => (c.allows p _).map_of b

lemma toRaw_reg (x) : X.RawRegOn Set.univ (c.toRaw.f x) :=
  Sheets.Good.regOn (U := ⊤) (c.good x)

lemma toRaw_apply (x) (p) :
    c.toRaw.f x p = (c.allows p ⟨trivial⟩).map.f x := rfl

lemma coords_apply (b) (p) :
    c.coords b p = c.ring b p ⟨trivial⟩ := rfl

def toSec : (rd f).cdga.cx.Hom X.secCx where
  f i := (X.termSec i).symm.toAddMonoidHom.comp (c.secPiece i).toAddMonoidHom
  comm h x := by
    apply X.rawVal_injective
    rw [X.rawVal_d]
    subst h
    exact (c.toRaw.map_d x.val).symm

lemma rawVal_toSec (i : ℤ) (x : (rd f).cdga.Piece i) :
    X.rawVal i (c.toSec.f i x) = c.toRaw.f x.val := rfl

lemma termSec_toSec (i : ℤ) (x : (rd f).cdga.Piece i) :
    X.termSec i (c.toSec.f i x) = c.secPiece i x := rfl

variable {c}

lemma AffineModel.toSec_bij (h : c.AffineModel) (i : ℤ) :
    Function.Bijective (c.toSec.f i) :=
  (X.termSec i).symm.bijective.comp (h.secPiece_bij i)

lemma AffineModel.toRaw_injective (h : c.AffineModel) :
    Function.Injective c.toRaw.f := by
  intro x y e
  exact h.secForms_bij.injective
    (Sheets.Hom.ext (funext fun p => funext fun _ => congrFun e p))

lemma AffineModel.exists_toRaw (h : c.AffineModel) (ω : X.raw) (g : X.RawRegOn Set.univ ω) :
    ∃ x, c.toRaw.f x = ω := by
  obtain ⟨x, e⟩ := h.secForms_bij.surjective (g.sec (U := ⊤))
  exact ⟨x, funext fun p => congrFun (congrFun (Sheets.Hom.ext_iff.mp e) p) ⟨trivial⟩⟩

lemma AffineModel.toRaw_mem_iff (h : c.AffineModel) (i : ℤ) (x) :
    c.toRaw.f x ∈ X.raw.deg i ↔ x ∈ (rd f).cdga.deg i := by
  refine ⟨fun e => ?_, c.toRaw.map_mem⟩
  obtain ⟨y, hy⟩ := X.exists_rawVal _ e (c.toRaw_reg x)
  obtain ⟨z, rfl⟩ := (h.toSec_bij i).surjective y
  rw [rawVal_toSec] at hy
  rw [← h.toRaw_injective hy]
  exact z.property

end RingCoord

section Naturality

lemma _root_.OAI.NumberTheory.Transcendence.Diff.triv_hom_ext
    {R : Type*} [CommRing R] (D : Diff (Prelog.triv R)) {E : CDGA}
    {φ ψ : D.cdga.Hom E} (h : ∀ r, φ.f (D.of r) = ψ.f (D.of r)) : φ = ψ := by
  refine D.hom_ext h fun m => ?_
  rw [(D.Dlog_eq_zero m).mpr (Diff.triv_dlog ..), map_zero, map_zero]

variable {A' B' : Type} [CommRing A'] [CommRing B']
variable {f : A →+* B} {f' : A' →+* B'}

/-- A ring square acts on relative forms. -/
lemma rdAllows (a : A →+* A') (b : B →+* B') (sq : b.comp f = f'.comp a) :
    (rd f).Allows (rd f') (Prelog.trivHom _ b) :=
  Diff.allows_over (fun x => (rd f').dx_const ⟨a x, (DFunLike.congr_fun sq x).symm⟩)

namespace RingCoord

variable {T : LogSch} {X : LogFam S} {Y : LogFam T} {u : T ⟶ S}
variable (c : X.RingCoord ⊤ f) (d : Y.RingCoord ⊤ f')

lemma map_toRaw (g : Y.Map X u) {b : B →+* B'}
    (h : (rd f).Allows (rd f') (Prelog.trivHom _ b))
    (hb : ∀ z, g.hom.hom.rawMap (c.coords z) = d.coords (b z))
    (x) : g.raw.f (c.toRaw.f x) = d.toRaw.f (h.map.f x) := by
  suffices e : g.raw.comp c.toRaw = d.toRaw.comp h.map from congrArg (fun v => v.f x) e
  refine Diff.triv_hom_ext _ fun z => ?_
  simp [toRaw_of, Map.raw_of, hb]

lemma map_toSec (g : Y.Map X u) {b : B →+* B'}
    (h : (rd f).Allows (rd f') (Prelog.trivHom _ b))
    (hb : ∀ z, g.hom.hom.rawMap (c.coords z) = d.coords (b z))
    (i : ℤ) (x : (rd f).cdga.Piece i) :
    (DiffSpace.sections.map g.space).f i (c.toSec.f i x) =
      d.toSec.f i (h.pieceMap i x) :=
  Y.rawVal_injective _ (c.map_toRaw d g h hb x.val)

end RingCoord
end Naturality

/-! ## Models from strictness -/

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B}

lemma _root_.OAI.NumberTheory.Transcendence.Diff.OmegaBC.rel_ordinary
    {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f}
    (h : φ.IsStrict) :
    (Diff.over (Prelog.triv B) f).OmegaBC (Diff.rel φ) (Prelog.trivHom _ (RingHom.id B)) :=
  ⟨(Diff.rel φ).ordinary_allows,
    IsBC.of_bijective _ Function.surjective_id (Diff.rel_ordinary_bijective h)⟩

lemma RingCoord.isModel_of_strict (c : X.RingCoord U f)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (sq : ∀ p hp, ∃ a, RingHom.LocalizedPushout f a (c.stalk p hp) (X.π.hom.mapOs p)) :
    c.IsModel := by
  intro p hp
  obtain ⟨_, h⟩ := sq p hp
  exact (Diff.OmegaBC.rel_ordinary (strict p hp.down)).comp h.omegaBC

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.AffineData.loc_comp
    {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {U : TopologicalSpace.Opens T} (w : R.AffineData U)
    {α : A →+* R.Sec U} (hα : Function.Bijective α) (p : T) (hp) :
    letI := ((R.germ U p hp).comp α).toAlgebra
    ∃ M : Submonoid A, IsLocalization M (R p) := by
  let := ((R.germ U p hp).comp α).toAlgebra
  let := (R.germ U p hp).toAlgebra
  let N := (w.toSpec ⟨p, hp.down⟩).asIdeal.primeCompl
  have : IsLocalization N (R p) := w.loc ⟨p, hp.down⟩
  let e := RingEquiv.ofBijective α hα
  exact ⟨_, IsLocalization.of_ringEquiv_left e
    (Submonoid.map_comap_eq_of_surjective e.surjective N) (fun _ => rfl)⟩

variable {V : S.X.Opens}

def squareCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (α : A →+* S.X.𝒪.Sec V) (β : B →+* X.X.𝒪.Sec U)
    (h : β.comp f = (X.π.hom.map𝒪.appLE e).comp α) :
    X.RingCoord U f where
  ring := β
  const a p hp := by
    rw [← RingHom.comp_apply, h]
    exact Diff.rel_dx _ _

lemma RingCoord.affineModel_of_square (c : X.RingCoord U f)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (α : A →+* S.X.𝒪.Sec V)
    (h : c.ring.comp f = (X.π.hom.map𝒪.appLE e).comp α)
    (ha : Function.Bijective α) (hb : Function.Bijective c.ring) :
    c.AffineModel := by
  refine ⟨c.isModel_of_strict strict fun p hp => ?_, hU, hb⟩
  obtain ⟨M, hM⟩ := hV.affineData.loc_comp ha (X.π.hom p) ⟨e hp.down⟩
  obtain ⟨N, hN⟩ := hU.affineData.loc_comp hb p hp
  exact ⟨_, .of_localization (RingHom.ext (fun a =>
    congrArg (fun s => s.app p hp) (DFunLike.congr_fun h a))) M N hM hN⟩

lemma _root_.AlgebraicGeometry.Scheme.Hom.secEquiv_appLE
    {X Y : Scheme.{0}} (g : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ g ⁻¹ᵁ V) (s : Γ(Y, V)) :
    X.secEquiv U (g.appLE V U e s) = g.map𝒪.appLE e (Y.secEquiv V s) := by
  refine (X.secEquiv_res (homOfLE e) (g.app V s)).trans ?_
  rw [g.secEquiv_app]
  rfl

/-- Coordinates in local section rings. -/
def appCoord (X : LogFam S) {U : X.X.Opens} (e : U ≤ X.π.hom ⁻¹ᵁ V) :
    X.RingCoord U (X.π.hom.appLE V U e).hom :=
  squareCoord e (S.X.secEquiv V).toRingHom (X.X.secEquiv U).toRingHom
    (RingHom.ext (X.π.hom.secEquiv_appLE e))

lemma affineModel_appCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (X.appCoord e).AffineModel :=
  (X.appCoord e).affineModel_of_square strict hU hV e (S.X.secEquiv V).toRingHom
    (RingHom.ext (X.π.hom.secEquiv_appLE e))
    (S.X.secEquiv V).bijective (X.X.secEquiv U).bijective

open Filter Topology in
lemma qcAt_of_strict (p : X.X) (strict : ∀ᶠ q in 𝓝 p, (X.π.log.stalk q).IsStrict) :
    X.diff.formTotal.QCAt p ∧ X.diff.omega.QCAt p ∧ ∀ i, (X.diff.piece i).QCAt p := by
  obtain ⟨V, hV, hp, _⟩ := ModSh.exists_affine (x := X.π.hom p) Filter.univ_mem
  obtain ⟨U, hU, hp, sub⟩ := ModSh.exists_affine (x := p)
    (inter_mem strict ((X.π.hom ⁻¹ᵁ V).isOpen.mem_nhds hp))
  have h := (affineModel_appCoord (X := X) (fun _ hm => (sub hm).2)
    (fun _ hm => (sub hm).1) hU hV).model
  exact ⟨h.forms.qcAt hp, h.omega.qcAt hp, fun i => (h.piece i).qcAt hp⟩

lemma formTotal_qc (h : X.π.IsStrict) : X.diff.formTotal.QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).1

lemma omega_qc (h : X.π.IsStrict) : X.diff.omega.QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).2.1

lemma piece_qc (h : X.π.IsStrict) (i : ℤ) : (X.diff.piece i).QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).2.2 i

lemma _root_.AlgebraicGeometry.Scheme.Hom.spSec_top_bijective
    {X : Scheme.{0}} (g : X ⟶ Sp A) [IsIso g] : Function.Bijective (g.spSec ⊤) := by
  rw [funext (g.spSec_eq ⊤)]
  have e := ConcreteCategory.bijective_of_isIso (g.app ⊤)
  have happ : g.appLE ⊤ ⊤ le_top = g.app ⊤ := g.appLE_eq_app
  rw [happ]
  exact (X.secEquiv ⊤).bijective.comp (e.comp Sp.global.bijective)

variable (X) (f) (s : S.X ⟶ Sp A) (t : X.X ⟶ Sp B)
variable (h : X.π.hom ≫ s = t ≫ Sp.map f)

include h in
lemma spCoord_square :
    (t.spSec ⊤).comp f =
      (X.π.hom.map𝒪.appLE (U := ⊤) (V := ⊤) le_top).comp (s.spSec ⊤) := by
  calc
    (t.spSec ⊤).comp f = (t ≫ Sp.map f).spSec ⊤ := (t.spSec_comp_map f ⊤).symm
    _ = (X.π.hom ≫ s).spSec ⊤ :=
      congrArg (fun g : X.X ⟶ Sp A => g.spSec ⊤) h.symm
    _ = _ := X.π.hom.comp_spSec s (U := ⊤) (V := ⊤) le_top

include h in
/-- Coordinates from a square of scheme morphisms. -/
def spCoord : X.RingCoord ⊤ f :=
  squareCoord (V := ⊤) le_top _ _ (spCoord_square X f s t h)

lemma coords_spCoord : (X.spCoord f s t h).coords = t.spCoord := rfl

lemma affineModel_spCoord [IsIso s] [IsIso t] (strict : X.π.IsStrict) :
    (X.spCoord f s t h).AffineModel := by
  have := IsAffine.of_isIso t
  have := IsAffine.of_isIso s
  exact (X.spCoord f s t h).affineModel_of_square (fun p _ => strict p)
    (isAffineOpen_top _) (isAffineOpen_top _) le_top _
    (spCoord_square X f s t h) s.spSec_top_bijective t.spSec_top_bijective

section

variable (Z : LogFam (LogSch.units (Sp A)))

def globalCoord : Z.RingCoord ⊤ (Sp.adj Z.π.hom) :=
  Z.spCoord _ (𝟙 (Sp A)) Z.X.toSpecΓ
    ((Category.comp_id Z.π.hom).trans (Sp.adj.left_inv Z.π.hom).symm)

lemma globalCoord_coords (b) (p) :
    Z.globalCoord.coords b p = Z.X.germOs ⊤ p trivial b :=
  Scheme.Hom.spCoord_toSpecΓ b p

lemma affineModel_globalCoord [IsAffine Z.X] (strict : Z.π.IsStrict) :
    Z.globalCoord.AffineModel := by
  let : IsIso (𝟙 (Sp A)) := IsIso.id _
  exact Z.affineModel_spCoord _ (𝟙 (Sp A)) _ _ strict

end

end LogFam
end OAI.NumberTheory.Transcendence
