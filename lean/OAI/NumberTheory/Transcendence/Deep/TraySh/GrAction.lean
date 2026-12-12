module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Fil
public import OAI.NumberTheory.Transcendence.Deep.Tray.GrFinite
public import OAI.NumberTheory.Transcendence.Geo.QC.Devissage
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
import OAI.NumberTheory.Transcendence.Deep.Absolute.UEtale

/-!
# Associated graded as residue modules

Construction of the action, and reduction of finiteness and
localization questions to the cohomology sheaves of graded pieces.
For U over a basic chart, we also record pointwise consequences of
strict localizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe r u v
variable {S T : Site} {R : Type r} {R' : Type*} [CommRing R] [CommRing R']

namespace CxSh

/-- Action by a variable ring. -/
structure RingAction (X : CxSh S) (P : RingSh S) where
  [act (x : S.pt) : (X.stalk x).Scalar (P x)]
  map (n : ℤ) : P.sheets.Map₂ (X.sheets n) (X.sheets n) (fun _ => (· • ·))

namespace RingAction

variable {X : CxSh S} {P : RingSh S} (a : X.RingAction P)

@[implicit_reducible] def scalar (α : R →+* P.Sections) : X.Scalar R :=
  letI := a.act
  { scalar x := (X.stalk x).compHom ((P.evalSections x).comp α)
    map n r _ _ := a.map n ((α r).isGlobal _) }

@[implicit_reducible] def homology (i : ℤ) : (X.H i).Action P :=
  letI := a.act
  { inst x := (inferInstance : Module (P x) ((X.stalk x).H i))
    map := by
      apply Sheets.Map₂.of_surjective (Sheets.Map.id P.sheets)
        (fun _ => Function.surjective_id) (X.cyclesCl i).map (X.cyclesCl_surjective i)
      intro U _ y hr hy
      refine (X.good_cl i (a.map i hr ((X.cyclesVal i).map hy))
        (fun x t => (X.cycle_cyclesVal i x (y x t)).smul _)).congr ?_
      intro x t
      dsimp only
      rw [X.cyclesCl_apply]
      exact Cx.cl_smul _ (X.cycle_cyclesVal i x (y x t))
  }

lemma scalar_homology (α : R →+* P.Sections) (i : ℤ) :
    letI := a.scalar α
    (a.homology i).scalar α = (inferInstance : (X.H i).Scalar R) :=
  rfl

end RingAction
end CxSh

namespace TraySh

variable (A : TraySh S) (i : ℕ)

lemma good_gr_iff (n : ℤ) {U : S.Obj}
    (s : S.Fam (fun x => ((A.gr i).stalk x).E n) U) :
    ((A.gr i).sheets n).Good s ↔
      (A.trunc i.succ).cdga.sheets.Good (fun x t => (A.stalk x).grVal (s x t)) :=
  Iff.rfl

@[implicit_reducible]
def grResAction : (A.gr i).RingAction A.res.A where
  act x := (A.stalk x).grScalar i (.id _)
  map n := by
    apply Sheets.Map₂.of_surjective A.red.ring.toId.good
      (fun x => (A.stalk x).red_ring_surjective)
      (Sheets.Map.id _) (fun _ => Function.surjective_id)
    intro U a s ha hs
    have ha' := (A.toTrunc i.succ).cdga.deg0.toId.good ha
    rw [good_gr_iff] at hs ⊢
    refine ((A.trunc i.succ).cdga.total.good_smul ha' hs).congr (fun x t => ?_)
    exact ((A.stalk x).grVal_smul (f := .id _) (a := a x t) rfl (s x t)).symm

@[implicit_reducible]
def grAction {P : RingSh S} (γ : P.Hom A.res.A) :
    (A.gr i).RingAction P where
  act x := (A.stalk x).grScalar i (γ.stalk x)
  map n _ _ _ ha := A.grResAction i |>.map n (γ.good ha)

/-! ## Dévissage -/

lemma gr_bounded : (A.gr i).Bounded :=
  ⟨⟨0, fun x => (A.stalk x).gr_isGE i⟩, ⟨i, fun x => (A.stalk x).gr_isLE i⟩⟩

lemma At.fil_acyclic {A : TraySh S} {L : ℕ∞} (ha : A.At L) {i : ℕ} (hi : L ≤ i) :
    (A.fil i).cx.Rsections.Acyclic := by
  apply CxSh.acyclic_rg_stalk
  intro x n
  have : Subsingleton (((A.fil i).cx.stalk x).E n) := (ha x).fil_zero hi n
  infer_instance

variable {A} {B : TraySh T}
variable [A.cdga.cx.Scalar R] [B.cdga.cx.Scalar R']
  [∀ i, (A.fil i).Stable R] [∀ i, (B.fil i).Stable R']
  [∀ i, (A.gr i).Scalar R] [∀ i, (B.gr i).Scalar R']

namespace Map

attribute [local irreducible] CxSh.Arrow.rg CxSh.god CxSh.sectionCx

variable {σ : R →+* R'} {f : Geom T S} (u : Map f A B)
    (la : ∀ i, (A.toGr i).Linear R) (lb : ∀ i, (B.toGr i).Linear R')
    (hs : u.cdga.cx.Semilinear σ)

include la lb hs

lemma semi_gr (i : ℕ) : (u.gr i).Semilinear σ := by
  have sf : (u.fil i).Semilinear σ := hs.restrict _
  intro x n r z
  have surj : Function.Surjective (((A.toGr i).app (f x)).f n) :=
    (A.stalk (f x)).toGr_surjective i n
  obtain ⟨y, rfl⟩ := surj z
  have nat (v) : ((u.gr i).app x).f n (((A.toGr i).app (f x)).f n v) =
      ((B.toGr i).app x).f n (((u.fil i).app x).f n v) :=
    congrArg (fun a => Cx.Hom.f a n v) ((u.app x).gr_toGr i)
  rw [← la i, nat, nat, sf, lb i]

lemma devissage (D : Cx.MapDevissage σ) {L : ℕ}
    (ha : A.At L) (hb : B.At L)
    (h : ∀ i, D.good (u.gr i).rg) :
    D.good u.cdga.cx.rg ∧ ∀ i, D.good (u.fil i).rg := by
  have sf (i) : (u.fil i).Semilinear σ := hs.restrict _
  have step (i) : D.good (u.fil (i+1)).rg ↔ D.good (u.fil i).rg :=
    D.rg_short (A.gr_shortExact i) (B.gr_shortExact i)
      (sf _) (sf _) (u.semi_gr la lb hs i)
      (CxSh.Subcomplex.linear_inclusion _) (la i)
      (CxSh.Subcomplex.linear_inclusion _) (lb i)
      (u.incFil_sq i) (u.toGr_sq i) (h i)
  have e (i) : D.good (u.fil i).rg ↔ D.good (u.fil 0).rg := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i).trans ih
  have z := (e L).mp (D.zero (sf L).rg (ha.fil_acyclic le_rfl) (hb.fil_acyclic le_rfl))
  refine ⟨?_, fun i => (e i).mpr z⟩
  exact (D.rg_iff_qiso (sf 0) hs
    (A.fil 0).linear_ι (B.fil 0).linear_ι A.fil_zero_qiso B.fil_zero_qiso
    (u.cdga.cx.ι_restrict _)).mp z

lemma hbc_of_Hgr (flat : σ.Flat) {L : ℕ} (ha : A.At L) (hb : B.At L)
    (h : ∀ i n j, IsBC σ (((u.gr i).H n).H j)) :
    u.cdga.cx.rg.HBC σ ∧ ∀ i, (u.fil i).rg.HBC σ :=
  u.devissage la lb hs (.hbc flat) ha hb fun i =>
    CxSh.Arrow.hbc_H (u.semi_gr la lb hs i) flat (gr_bounded ..).hBounded
      (gr_bounded ..).hBounded (h i)

end Map

lemma finite_of_Hgr [IsNoetherianRing R]
    (la : ∀ i, (A.toGr i).Linear R) {L : ℕ} (ha : A.At L)
    (h : ∀ i n, ((A.gr i).H n).IsHFinite R) :
    A.cdga.cx.Rsections.IsHFinite R :=
  ((Map.id A).devissage la la
    (σ := RingHom.id R) (fun _ _ _ _ => rfl) (.hFinite _) ha ha fun i =>
      CxSh.isHFinite_H (gr_bounded ..).hBounded (h i)).1

end TraySh

/-! ## Locality for basic U in a more general square

Allow the base to vary by a formally étale ring map. -/

namespace Tray

namespace Hom
variable {A B C : Tray}

lemma comp_gr_H (ψ : B.Hom C) (φ : A.Hom B) (i : ℕ) (n : ℤ) :
    ((ψ.comp φ).gr i).H n = ((ψ.gr i).H n).comp ((φ.gr i).H n) := by
  have e : (ψ.comp φ).gr i = (ψ.gr i).comp (φ.gr i) :=
    ψ.toFrame.comp_gr φ.toFrame i
  rw [e, Cx.Hom.comp_H]

lemma id_gr_H (A : Tray) (i : ℕ) (n : ℤ) :
    ((id A).gr i).H n = .id _ := by
  have e : (id A).gr i = .id _ := Frame.Hom.id_gr A.toFrame i
  rw [e, Cx.Hom.id_H]

lemma IsIso.gr_qiso {φ : A.Hom B} (h : φ.IsIso) (i : ℕ) : (φ.gr i).Qiso := by
  intro n
  constructor
  · have e := comp_gr_H (φ.symm h) φ i n
    rw [symm_comp, id_gr_H] at e
    exact Function.LeftInverse.injective (fun x => DFunLike.congr_fun e.symm x)
  · have e := comp_gr_H φ (φ.symm h) i n
    rw [comp_symm, id_gr_H] at e
    exact Function.RightInverse.surjective (fun x => DFunLike.congr_fun e.symm x)

end Hom

namespace U

private lemma gr_isBC_right (σ : R →+* R') (et : σ.FormallyEtale)
    {P : PLRing} {f : (basic R).res.Hom P} {g : (basic R').res.Hom P}
    (h : (PLRing.Hom.id P).comp f = g.comp (basicMap σ).res)
    (L : ℕ) (i : ℕ) (n : ℤ) :
    letI := scalarGr L f i
    letI := scalarGr L g i
    IsBC (.id P.A) (((map (le_refl (L : ℕ∞)) _ _ h).gr i).H n) := by
  let := scalarGr L f i
  let := scalarGr L g i
  let := σ.toAlgebra
  let : Algebra.FormallyEtale R R' := et
  let j := map (le_refl (L : ℕ∞)) _ _ h
  have hj : j.IsIso := isIso_etale (ENat.natCast_ne_top _) h _ (map_base _ _ _ h)
    (map_residue _ _ _ h) (map_x _ _ _ h) (map_m _ _ _ h)
  have hl : (j.gr i).Linear P.A := map_semilinear_gr _ _ _ h i
  exact (IsBC.iff_bijective_id ((j.gr i).HLinear hl n)).mpr (hj.gr_qiso i n)

lemma gr_isBC_basic [GrLocality.{r, u, u, v, v}]
    {k : Type r} [CommRing k] (σ : k →+* R') (et : σ.FormallyEtale)
    {P : PLRing.{u, u}} {Q : PLRing.{v, v}}
    {f : (basic k).res.Hom P} {g : (basic R').res.Hom Q}
    (p : P.Hom Q) (h : p.comp f = g.comp (basicMap σ).res)
    (M : Submonoid P.A)
    (hl : letI := p.ring.toAlgebra; IsLocalization M Q.A)
    (hp : p.log.IsStrict) (L i : ℕ) (n : ℤ) :
    letI := scalarGr L f i
    letI := scalarGr L g i
    IsBC p.ring (((map (le_refl (L : ℕ∞)) _ _ h).gr i).H n) := by
  let m := p.comp f
  let := scalarGr L f i
  let := scalarGr L g i
  let := scalarGr L m i
  have h' : (PLRing.Hom.id Q).comp m = g.comp (basicMap σ).res := h
  have e : map (le_refl (L : ℕ∞)) _ _ h =
      (map le_rfl _ _ h').comp (mapOver (g := m) L p rfl) := by
    rw [mapOver, comp_map]; rfl
  rw [e, Hom.comp_gr_H]
  exact (gr_isBC_right σ et h' L i n).comp
    (GrLocality.isBC p (show p.comp f = m from rfl) M hl hp
      (L := L) (fun e => (ENat.natCast_ne_top _ e).elim) i n)

end U
end Tray

namespace PDBase.Valid

variable {k : Type r} [CommRing k]
variable {P : PLRing.{u, u}} {c : (Prelog.units k).bundle.Hom P}

lemma finite_basic [Tray.U.GrFinite.{r, u, u}] [IsNoetherianRing k]
    (hc : (basic k).Valid c)
    (hf : c.ring.FiniteType) (ht : ∀ m, IsUnit (P.α m))
    (L : ℕ∞) (i : ℕ) (n : ℤ) :
    letI := Tray.U.scalarGr L hc.boundary i
    Module.Finite P.A (((hc.univ L).gr i).H n) := by
  let : IsNoetherianRing (basic k).tray.res.A :=
    isNoetherianRing_of_surjective k _ (basic k).drop.ring (basic k).drop_surjective
  have h : (hc.boundary.comp (basic k).drop).ring.FiniteType := by rwa [hc.boundary_drop]
  rw [PLRing.Hom.comp_ring] at h
  exact Tray.U.GrFinite.finite L hc.boundary (Tray.discrete_at _ _ _)
    (RingHom.FiniteType.of_comp_finiteType h) ht i n

end PDBase.Valid

/-! ## U in a basic chart -/

namespace PLRingSh.Chart

variable {P : PLRingSh.{_, u, u} S} {Q : PLRingSh.{_, v, v} T}
variable (c : Chart (Prelog.units R).bundle P)
variable (d : Chart (Prelog.units R').bundle Q)
variable (L : ℕ)

abbrev u : TraySh S := c.valid_basic.univ L

abbrev uScal : (c.u L).cdga.ConstMap R := (c.valid_basic.base L).scal

@[implicit_reducible]
def uScalar : (c.u L).cdga.cx.Scalar R := (c.uScal L).scalar

lemma uLevel : (c.u L).At L := c.valid_basic.level _

attribute [local instance] uScalar

lemma uStable (i : ℕ) : ((c.u L).fil i).Stable R :=
  TraySh.stable_fil (c.uScal L) i

abbrev uGrAction (i : ℕ) : ((c.u L).gr i).RingAction P.A :=
  (c.u L).grAction i (c.valid_basic.residue L).ring.toId

@[implicit_reducible]
def uGrScalar (i : ℕ) : ((c.u L).gr i).Scalar R :=
  (c.uGrAction L i).scalar c.sections.ring

attribute [local instance] uStable uGrScalar

lemma u_toGr_linear (i : ℕ) : ((c.u L).toGr i).Linear R := by
  have e := c.valid_basic.triangle L
  intro x
  exact ((c.u L).stalk x).toGr_semilinear (f := (c.uScal L).app x) (.id _)
    (fun r => PLRing.Hom.congr_ring (congr_stalk e.symm x) r) i

abbrev uGrHomology (i : ℕ) (n : ℤ) : (((c.u L).gr i).H n).Action P.A :=
  (c.uGrAction L i).homology n

lemma uGrHomology_compat (i : ℕ) (n : ℤ) :
    (c.uGrHomology L i n).Compat c.sections.ring :=
  fun _ _ _ => rfl

@[implicit_reducible]
def uGrMod (i : ℕ) (n : ℤ) : ModSh P.A := (c.uGrHomology L i n).modSh

lemma uGrMod_finite [Tray.U.GrFinite.{r, u, u}] [IsNoetherianRing R]
    (x) (hf : (c.stalk x).ring.FiniteType)
    (ht : ∀ m, IsUnit ((P.stalk x).α m)) (i : ℕ) (n : ℤ) :
    Module.Finite (P.A x) (c.uGrMod L i n x) :=
  (c.valid_basic x).finite_basic hf ht L i n

variable {f : Geom T S} (σ : R →+* R') (p : P.Map Q f)
    (h : c.post p = d.pre (Prelog.unitsMap σ).bundle)

include h in
lemma liesOver : p.ring.LiesOver σ c.sections.ring d.sections.ring :=
  RingSh.Map.liesOver_of_stalk fun x a =>
    PLRing.Hom.congr_ring (congr_stalk h x) a

abbrev uMap : TraySh.Map f (c.u L) (d.u L) :=
  c.valid_basic.map d.valid_basic le_rfl (PDBase.basic_map σ) p h

lemma u_isPull [Tray.U.GrLocality.{r, u, u, v, v}] (et : σ.FormallyEtale)
    (loc : ∀ x, ∃ M : Submonoid (P.A (f x)),
      letI := (p.ring x).toAlgebra
      IsLocalization M (Q.A x))
    (st : p.log.IsStrict) (i : ℕ) (n : ℤ) :
    (c.uGrHomology L i n).IsPull (d.uGrHomology L i n) p.ring
      (((c.uMap d L σ p h).gr i).H n).hom := by
  intro x
  obtain ⟨M, hM⟩ := loc x
  exact Tray.U.gr_isBC_basic σ et (p.stalk x)
    ((c.valid_basic (f x)).square (d.valid_basic x) (PDBase.basic_map σ) (congr_stalk h x))
    M hM (st x) L i n

attribute [local irreducible] CxSh.Arrow.rg CxSh.god CxSh.sectionCx
  TraySh.U TraySh.U.map

lemma u_finite [IsNoetherianRing R]
    (hf : ∀ i n, (((c.u L).gr i).H n).IsHFinite R) :
    (c.u L).cdga.cx.Rsections.IsHFinite R :=
  TraySh.finite_of_Hgr (c.u_toGr_linear L) (c.uLevel L) hf

lemma u_semi : (c.uMap d L σ p h).cdga.cx.Semilinear σ :=
  (c.valid_basic.map_scal d.valid_basic le_rfl (PDBase.basic_map σ) p h).semilinear

lemma u_hbc (flat : σ.Flat)
    (hb : ∀ i n j, IsBC σ ((((c.uMap d L σ p h).gr i).H n).H j)) :
    (c.uMap d L σ p h).cdga.cx.rg.HBC σ ∧
      ∀ i, ((c.uMap d L σ p h).fil i).rg.HBC σ :=
  TraySh.Map.hbc_of_Hgr _ (c.u_toGr_linear L) (d.u_toGr_linear L)
    (c.u_semi d L σ p h) flat (c.uLevel L) (d.uLevel L) hb

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence
