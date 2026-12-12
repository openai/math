module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Compactification.GoodPairs
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair.RegularBase
import OAI.NumberTheory.Transcendence.Geo.Along.HBC
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact
import OAI.NumberTheory.Transcendence.Geo.Deligne.Integrators
import OAI.NumberTheory.Transcendence.Deligne.WeightConvolution
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

-- Reuse `convolution_iff` etc.
import all OAI.NumberTheory.Transcendence.Deligne.DiagonalWeight

/-!
# Local inputs to Compactification transfer

For the whole category of proper good pairs. Ports from Geo/Deligne/
{MixedLog,CompactRecipe,DiagonalWeight}; the transfer ingredient is strictness
on every cell, as a consequence of purity on the individual boundary-strata
side.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Compactification

open Geo Deligne Cell Function

attribute [local implicit_reducible] GoodPair.openF

variable {K : Type} [Field K] (s : K →+* ℂ) (A : Cell (Pairs K))

local notation "U" => GoodPair.openF (Sp K)

section Local

open Analytic

@[implicit_reducible] private def R : Coeffs (onU s) :=
  (PlotCat.smoothCoeffs .hol).pre (plots s)

private def u : (hol s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (plots s)

private def a : (logarithmic s).Arrow (R s) :=
  (u s).arrow.comp (logOpen s)

private def b : (B s ℂ).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (plots s)

private def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (plots s)

private def c : (B s ℂ).Hom (B s ℂ) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

private lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (logOpen s).base).trans (logOpen_base s)

private lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (plots s)) (PlotCat.smoothBar_twice _)

private lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (plots s)) (PlotCat.smoothBar_const _).single

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

private lemma isPure [Purity] : Coeffs.Log.PureOpen (pole s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := Purity.opposed Y (Sp.pt s)

private lemma co_qiso : (co s).Qiso :=
  fun X => Form.holConst_qiso (X.U.pt (Sp.pt s))

private lemma u_q : (u s).Qiso :=
  fun X => Form.shOfHol_qiso (X.U.pt (Sp.pt s))

private lemma PB_qiso : (PB s).Qiso := by
  intro X
  unfold PB
  rw [Coeffs.Hom.Rpush_app]
  exact (co_qiso s X).Rpush _

section

attribute [local irreducible] logarithmic hol logOpen u

private lemma PL_smooth :
    ((u s).Rpush (j s)).comp (PL s) = (j s).Radjoint (a s) (a_base s) := by
  have h := (j s).Radjoint_square (a := (u s).arrow) (b := Coeffs.Arrow.id _)
    (j s) (logOpen_base s) (a_base s)
    (Coeffs.Arrow.comp_id _).symm ((Sites.Map.id_comp _).trans (Sites.Map.comp_id _).symm)
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow, Coeffs.Hom.arrow_Rpush]
  exact h.trans (Coeffs.Arrow.comp_id _)

private lemma PL_qiso [Purity] : (PL s).Qiso := by
  intro X
  have q : (((u s).Rpush (j s)).app X).Qiso := by
    rw [Coeffs.Hom.Rpush_app]
    exact (u_q s X).Rpush _
  apply q.cancel_left
  rw [← Coeffs.Hom.comp_app, PL_smooth, Sites.Map.Radjoint_app]
  exact ((isPure s).opposed X).qi

end

private lemma H_bb (X) : ((hol s).obj X).BoundedBelow :=
  ⟨0, DiffSpace.deRham_isGE ((holSpaces s).obj X.U)⟩

section

attribute [local irreducible] logOpen co
  logarithmic hol

private lemma cellHF {J : Type*} [Category* J] (X : Cell J)
    {P Q : Jᵒᵖ ⥤ Cx} {f g : Cx.NatX P Q} {n : ℤ}
    (e : ((Integrator.cell X).HF n).map f.toNatTrans = ((Integrator.cell X).HF n).map g.toNatTrans)
    (z) :
    (X.cohNat f).H n z = (X.cohNat g).H n z :=
  ConcreteCategory.congr_hom e z

private lemma switchVia (n : ℤ) (z : (logarithmic s).hcell A n) (x : (B s ℂ).hcell A n) :
    (PL s).hcell A n z = (PB s).hcell A n
      ((A.cohNat ((j s).leray (B s ℂ))).H n x) ↔
    (A.cohNat (logOpen s).rg).H n z = (A.cohNat (co s).rg).H n x := by
  have inj := (A.qiso_cohNat (fun _ => (j s).leray_qiso _ (H_bb s) _) n).1
  let I := Integrator.cell A
  have e := (j s).leray_Radjoint_any (I.HF n)
    (fun _ h => (ConcreteCategory.isIso_iff_bijective _).mpr (I.qiso h n))
    (H_bb s) (logOpen s) (logOpen_base s)
  have g :
      (A.cohNat ((j s).leray (hol s))).H n ((A.cohNat (logOpen s).rg).H n z) =
      (PL s).hcell A n z := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cell.cohNat_comp]
    exact cellHF A e z
  rw [← inj.eq_iff, g, ← A.cohNat_H_square ((co s).leray (j s))]
  rfl

end

private lemma via_map {D : (Pairs K)ᵒᵖ ⥤ Cx} {E F : (SchFT K)ᵒᵖ ⥤ Cx}
    (u : Cx.NatX D ((U).op ⋙ F)) (v : Cx.NatX E F) (n z x) :
    (A.cohNat u).H n z = (A.cohNat (v.whisker (U).op)).H n ((A.cohMapIso U E).hom.H n x) ↔
      (A.cohAlong U u).H n z = ((A.map U).cohNat v).H n x := by
  have inj : Injective ((A.cohMapIso U F).hom.H n) := (Cx.isoH _ _).injective
  have e : (A.cohMapIso U F).hom.H n ((A.cohAlong U u).H n z) = (A.cohNat u).H n z := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Cell.cohMapIso_cohAlong]
  rw [← inj.eq_iff, e, Cx.Hom.H_square (Cell.cohMapIso_nat _ _ v) n x]

section
open DiffSpace

private def sectionInput {J : Type*} [Category* J] (C : Cell J) (V : J ⥤ DiffSpace)
    (n : ℤ) (z : (C.coh (derived.eval V)).H n) : (deRham.coeffs V).hcell C n := z

private def logIn (n : ℤ) (z : (A.coh (LogHol s)).H n) : (logarithmic s).hcell A n :=
  sectionInput A (logHolSpaces s) n z

private lemma via_log {J : Type*} [Category* J] (C : Cell J) (V W : J ⥤ DiffSpace)
    (f : V ⟶ W) (n : ℤ) (z : (C.coh (derived.eval W)).H n) :
    HEq ((C.cohNat (deRham.nat f).rg).H n (sectionInput C W n z))
      ((C.cohNat (derived.nat f)).H n z) := .refl _

private lemma via_log_open (n : ℤ) (z : (A.coh (LogHol s)).H n) :
    HEq ((A.cohNat (logOpen s).rg).H n (logIn s A n z)) ((A.cohNat (LogHolOpen s)).H n z) :=
  via_log A _ _ (spacesOpenHol s) n z

end

private lemma eq_iff_eq {T T' : Type} {a c : T} {b d : T'}
    (e : HEq a b) (f : HEq c d) : a = c ↔ b = d := by
  cases e
  cases f
  rfl

private lemma via_const (n x) :
    HEq ((A.cohNat (co s).rg).H n x) ((A.cohNat ((toHol s).whisker (U).op)).H n x) :=
  .refl _

private lemma via_switch (n : ℤ) (z : (A.coh (LogHol s)).H n) (x) :
    (A.cohNat (logOpen s).rg).H n (logIn s A n z) = (A.cohNat (co s).rg).H n x ↔
      (A.cohNat (LogHolOpen s)).H n z = (A.cohNat ((toHol s).whisker (U).op)).H n x :=
  eq_iff_eq (via_log_open s A n z) (via_const s A n x)

private lemma via_open (n z x) :
    Match s A n z x ↔
      (A.cohAlong U (LogHolOpen s)).H n z =
        ((A.map U).cohNat (toHol s)).H n
          ((inside A).betSh (SFT.anFunctor (Sp.pt s)) ℂ n x) := by
  let y := (inside A).betSh (SFT.anFunctor (Sp.pt s)) ℂ n x
  let b := (A.cohMapIso U (anGod s ℂ)).hom.H n y
  exact (switchVia s A n (logIn s A n z) b).trans ((via_switch s A n z b).trans
    (via_map (E := anGod s ℂ) (F := Hol s) A (LogHolOpen s) (toHol s) n z y))

lemma algebraic_open [CharZero K] : (LogOpen K).Qiso :=
  fun X => X.unop.qiso_open

variable [Purity]

lemma comparisonsGlobal : ComparisonsGlobal s where
  poincare := co_qiso s
  pb := PB_qiso s
  pl := PL_qiso s

lemma comparisons (h : ActualTheory s) : Comparisons s A :=
  letI := s.charZero
  have alg := A.qiso_cohAlong U (fun _ => algebraic_open _)
  { algebraic := alg
    deRham := fun n => (h.smooth _ n (smooth_inside A)).algebraic.comp (alg n)
    analytic := A.qiso_cohAlong U (fun _ => Purity.qiso s _)
    cellB := A.qiso_cohNat (fun _ => (PB_qiso s _).rg)
    cellL := A.qiso_cohNat (fun _ => (PL_qiso s _).rg)
    match_iff := via_open s A
    period := fun n z x => by
      have e :
          (A.cohAlong U (LogHolOpen s)).comp (A.cohNat (LogtoHol s)) =
          ((A.map U).cohNat (NtoHol s)).comp (A.cohAlong U (LogOpen K)) := by
        rw [Cell.cohAlong_pre, Cell.cohAlong_post, LogtoHol_open]
      rw [via_open, Cx.Hom.H_square e]
      exact (h.smooth _ n (smooth_inside A)).periods _ x }

omit [Purity] in
open DiffSpace in
private lemma strict_eval (V : Pairs K ⥤ DiffSpace) (n p : ℤ)
    (h : Injective ((Integrator.cell A).hmap ((deRham.coeffs V).cut p).ι.rg n)) :
    Injective ((A.cohNat ((incF p).eval V)).H n) := h

lemma strict (n p : ℤ) :
    Injective ((A.cohNat (LogHolinc s p)).H n) :=
  strict_eval A (logHolSpaces s) n p ((isPure s).injective_cut (Integrator.cell A) p n)

abbrev wtest (R : Type) [CommRing R] :
    FilTest ((U).op ⋙ anGod s R) :=
  (j s).weightTest (B s R)

lemma strictW (n w : ℤ) :
    Injective ((A.cohNat ((wtest s ℂ).inc w)).H n) :=
  (isPure s).injective_weight (Integrator.cell A) w n

open DiffSpace

attribute [local irreducible] derived derivedF logs logHol Cx.Hom.H

include s in
lemma strictD [ToHol] (n p : ℤ) :
    Injective ((A.cohNat (Loginc K p)).H n) := by
  let := s.toAlgebra
  have f := (((ToHol.hbc (.cut p) s).cohNat A
    (inferInstanceAs (Module.Flat K ℂ))).isBC n).field_injective
  intro x y h
  apply f
  apply strict s A n p
  exact (A.cohNat_H_square (logHolMap_compare s (incF p)) n x).symm.trans
    ((congrArg _ h).trans (A.cohNat_H_square (logHolMap_compare s (incF p)) n y))

end Local

/-! ### Weight diagonal -/

section Weight

open Cx
open DiagonalWeight (mono_level convolution_iff image_iff)

lemma qiso_wtest (R : Type) [CommRing R] :
    (wtest s R).via.Qiso :=
  (j s).leray_qiso _ (fun _ => ⟨0, fun _ => single.isGE⟩)

variable (R : Type) [CommRing R]

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg
  CxSh.Arrow.god CxSh.Arrow.push Geom.pushCx Cell.betSh

private abbrev diag := (j s).weights (B s R)

private lemma compare (n w : ℤ) (y : (inside A).HB (Sp.pt s) R n) :
    transport s A R n y ∈ Set.range ((diagonal s A R (w-n)).ι.H n) ↔
      ∃ x, (total s A R).Cycle x ∧ (total s A R).cl x = transport s A R n y ∧
        (diag s R).Convolution A (w-n) x := by
  rw [image_iff]
  exact exists_congr fun x => and_congr_right' (and_congr_right'
    (convolution_iff A (diag s R) (w-n) x))

attribute [local instance] Cx.ScalarF.comp
private lemma transport_apply (n : ℤ) (y) :
    transport s A R n y = (leray s A R).H n
      ((A.cohMapIso U (anGod s R)).hom.H n ((inside A).betSh _ _ _ y)) := rfl

private lemma transport_coefficients (h : ActualTheory s)
    {S : Type} [CommRing S] (a : R →+* S) (n : ℤ) (y) :
    transport s A S n ((inside A).coeffB (Sp.pt s) n a y) =
      (changeCoefficients s A a).H n (transport s A R n y) := by
  let u := Coeffs.Hom.const (anSites s) (single.map 0 a.toAddMonoidHom)
  have e : (inside A).betSh _ _ _ ((inside A).coeffB (Sp.pt s) n a y) =
      ((inside A).cohNat u.rg).H n ((inside A).betSh _ _ _ y) := by
    apply ((h.betti _ _ _).betSh_eq ..).mpr
    unfold u
    rw [← Coeffs.Hom.rg_arrow, Coeffs.Hom.const_arrow]
    exact ((h.betti ..).zig_betSh y).post a.toAddMonoidHom
  rw [transport_apply, e, transport_apply]
  refine (congrArg ((leray s A S).H n) (Cx.Hom.H_square
    (cohMapIso_nat (A := A) U _ u.rg) n ((inside A).betSh _ _ _ y))).trans ?_
  exact A.cohNat_H_square ((u.pre U).leray (j s)).symm n
    ((A.cohMapIso U (anGod s R)).hom.H n ((inside A).betSh _ _ _ y))

set_option maxHeartbeats 800000 in
lemma filtration (h : ActualTheory s) : Filtration s A R := by
  have hm : Monotone (T s A R) := mono_level A (diag s R)
  have hl (m : ℤ) : (truncationMap s A R m).Linear R :=
    cohNat_linear ((RJ s R).truncLE m).linear_ι.rg
  have sl (p : ℤ) : (L s A R p).Stable R := by
    constructor
    intro n r x hx i hi q
    rw [val_smul, hx i hi, smul_zero]
  have st (m : ℤ) : (T s A R m).Stable R := by
    have : Fact ((truncationMap s A R m).Linear R) := ⟨hl m⟩
    unfold T
    infer_instance
  have q : (leray s A R).Qiso :=
    A.qiso_cohNat fun _ => qiso_wtest s R _
  exact {
    monoL := fun _ _ e _ _ hx i hi => hx i (by omega)
    monoT := hm
    mono := fun _ _ e => iSup_mono fun _ => inf_le_inf le_rfl (hm (by omega))
    linear := hl
    injective := fun m _ => A.inj_cohNat _ fun _ => (diag s R).inj m _ _
    stableL := sl
    stableT := st
    stable := fun _ => by unfold diagonal; infer_instance
    component := fun m _ => convolution_iff A (diag s R) m
    leray_qiso := q
    bijective := fun n => (q n).comp ((iso_qiso (A.cohMapIso _ _) n).comp
      (h.betti ..).bijective_betSh)
    smul := by
      intro n r y
      rw [transport_apply, transport_apply, betSh_smul]
      have hlin : (leray s A R).Linear R := cohNat_linear ((j s).linear_leray _)
      exact (congrArg ((leray s A R).H n)
        ((A.cohMapIso_linear U (anGod s R) R).H_smul r
          ((inside A).betSh _ _ _ y))).trans (hlin.H_smul ..)
    coefficients := transport_coefficients s A R h
  }

lemma diagonal_iff (n w : ℤ) (y : (inside A).HB (Sp.pt s) R n) :
    transport s A R n y ∈ Set.range ((diagonal s A R (w-n)).ι.H n) ↔
      (A.cohMapIso U (anGod s R)).hom.H n
          ((inside A).betSh (SFT.anFunctor (Sp.pt s)) R n y)
        ∈ (wtest s R).onCoh A n w := by
  rw [compare]
  exact ((diag s R).coh_dec_H A w (transport s A R n y)).symm

end Weight

/-! ### Transfer of strict levels -/

namespace Transfer

variable {J : Type*} [Category* J]

section
variable {X : Jᵒᵖ ⥤ Cx} {C D : Cell J} (f : C ⟶ D) (n : ℤ)

private lemma square {Y : Jᵒᵖ ⥤ Cx} (i : Cx.NatX X Y) (x : (D.coh X).H n) :
    (pull Y f).H n ((D.cohNat i).H n x) =
      (C.cohNat i).H n ((pull X f).H n x) :=
  Cx.Hom.H_square (cohNat_naturality i f) n x

private lemma δ_square {Y : Jᵒᵖ ⥤ Cx} (i : Cx.NatX X Y) (x : (C.coh X).H n) :
    coneδ Y f rfl ((C.cohNat i).H n x) =
      ((cone f).cohNat i).H (n+1) (coneδ X f rfl x) := by
  obtain ⟨x, rfl⟩ := (C.HShift X (add_comm 1 n)).surjective x
  rw [← HShift_nat, coneδ_HShift, coneδ_HShift, map_neg, square]

structure Strict (t : FilTest X) : Prop where
  via : t.via.Qiso
  injective (w : ℤ) (C : Cell J) (n : ℤ) : Injective ((C.cohNat (t.inc w)).H n)

lemma reflect (t : FilTest X) (h : Strict t) (hf : Injective ((pull X f).H n))
    (w : ℤ) (x) :
    x ∈ t.onCoh D n w ↔ (pull X f).H n x ∈ t.onCoh C n w := by
  refine ⟨t.pull_mem f, ?_⟩
  rintro ⟨y, hy⟩
  rw [← square] at hy
  have δ : coneδ _ f rfl y = 0 := by
    apply h.injective w
    rw [map_zero, ← δ_square, hy]
    exact ((coneLES ..).right _ _).mpr ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := ((coneLES ..).right _ _).mp δ
  obtain ⟨z, hz⟩ := (D.qiso_cohNat (fun _ => h.via _) n).surjective
    ((D.cohNat (t.inc w)).H n u)
  rw [← square, ← hz, square, square] at hy
  have hz' : z = x := hf ((C.qiso_cohNat (fun _ => h.via _) n).injective hy)
  subst z
  exact ⟨u, hz.symm⟩

end

variable {I R : Type*} [Category* I] [Category* R]
  {F : I ⥤ J} (v : J ⥤ R) {C : Cell I} {D : Cell J}

def image (f : C.map F ⟶ D) : C.map (F ⋙ v) ⟶ D.map v :=
  (C.mapCompIso F v).hom ≫ mapMap v f

private lemma image_nat (f : C.map F ⟶ D) (X : Rᵒᵖ ⥤ Cx) :
    (C.cohMapIso (F ⋙ v) X).hom.comp (pull X (image v f)) =
      (C.cohMapIso F (v.op ⋙ X)).hom.comp
        ((pull (v.op ⋙ X) f).comp (D.cohMapIso v X).hom) := by
  change pull X _ ≫ _ = (_ ≫ _) ≫ _
  rw [← cohMapIso_naturality, image, pull_comp, Category.assoc, Category.assoc]
  congr 1
  ext
  simp

private lemma image_H (f : C.map F ⟶ D) (X : Rᵒᵖ ⥤ Cx) (n : ℤ) (x) :
    (C.cohMapIso (F ⋙ v) X).hom.H n ((pull X (image v f)).H n x) =
      (C.cohMapIso F (v.op ⋙ X)).hom.H n
        ((pull (v.op ⋙ X) f).H n ((D.cohMapIso v X).hom.H n x)) := by
  rw [Cx.Hom.H_square (image_nat v f X), Cx.Hom.comp_H]
  rfl

lemma iff_of_image (f : C.map F ⟶ D) {X : Rᵒᵖ ⥤ Cx}
    (t : FilTest (v.op ⋙ X)) (h : Strict t) (n : ℤ)
    (hf : Injective ((pull X (image v f)).H n)) (w : ℤ) (x) :
    (D.cohMapIso v X).hom.H n x ∈ t.onCoh D n w ↔
      (C.cohMapIso (F ⋙ v) X).hom.H n ((pull X (image v f)).H n x)
        ∈ (t.pre F.op).onCoh C n w := by
  have hinj : Injective ((pull (v.op ⋙ X) f).H n) := by
    intro a b e
    obtain ⟨a, rfl⟩ := (Cx.iso_qiso (D.cohMapIso v X) n).surjective a
    obtain ⟨b, rfl⟩ := (Cx.iso_qiso (D.cohMapIso v X) n).surjective b
    apply congrArg
    apply hf
    apply (Cx.iso_qiso (C.cohMapIso (F ⋙ v) X) n).injective
    rw [image_H, image_H, e]
  rw [image_H, reflect f n t h hinj w]
  exact (t.map_mem_iff F C _).symm

/-! Test for inputs in ordinary interior cohomology, using levels on
the compactification. For analytic and algebraic Hodge. -/

structure Reader (X Y : Rᵒᵖ ⥤ Cx.{0}) where
  input : Cx.NatX X Y
  total : Jᵒᵖ ⥤ Cx.{0}
  level : ℤ → Jᵒᵖ ⥤ Cx.{0}
  read : Cx.NatX total (v.op ⋙ Y)
  inc (w : ℤ) : Cx.NatX (level w) total

namespace Reader

variable {v} {X Y : Rᵒᵖ ⥤ Cx.{0}} (r : Reader v X Y)

def Reads (D : Cell J) (n w : ℤ) (x : ((D.map v).coh X).H n) : Prop :=
  ∃ z, (D.cohAlong v r.read).H n ((D.cohNat (r.inc w)).H n z) =
    ((D.map v).cohNat r.input).H n x

def test : FilTest (v.op ⋙ X) where
  target := v.op ⋙ Y
  level := r.level
  via := r.input.whisker v.op
  inc w := r.read.comp (r.inc w)

lemma reads_iff (D : Cell J) (n w : ℤ) (x) :
    r.Reads D n w x ↔
      (D.cohMapIso v X).hom.H n x ∈ r.test.onCoh D n w := by
  apply exists_congr
  intro z
  rw [← (Cx.iso_qiso (D.cohMapIso v Y) n).injective.eq_iff,
    Cx.Hom.H_square (cohMapIso_nat _ _ r.input),
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, cohMapIso_cohAlong,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_comp]
  rfl

def pre (F : I ⥤ J) : Reader (F ⋙ v) X Y where
  input := r.input
  total := F.op ⋙ r.total
  level w := F.op ⋙ r.level w
  read := r.read.whisker F.op
  inc w := (r.inc w).whisker F.op

lemma reads_iff_of_image (f : C.map F ⟶ D) (h : Strict r.test)
    (n : ℤ) (hf : Injective ((pull X (image v f)).H n)) (w : ℤ) (x) :
    r.Reads D n w x ↔ (r.pre F).Reads C n w ((pull X (image v f)).H n x) := by
  rw [reads_iff, reads_iff]
  exact iff_of_image v f r.test h n hf _ _

set_option maxHeartbeats 800000 in
lemma strict (h : (r.input.whisker v.op).Qiso) (hr : r.read.Qiso)
    (hs : ∀ w D n, Injective ((Cell.cohNat D (r.inc w)).H n)) :
    Strict r.test := by
  refine ⟨h, fun w D n => ?_⟩
  change Injective ((D.cohNat (r.read.comp (r.inc w))).H n)
  rw [cohNat_comp, Cx.Hom.comp_H]
  exact (D.qiso_cohNat (fun _ => hr _) n).injective.comp (hs w D n)

end Reader
end Transfer

open Transfer

section
attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

@[implicit_reducible] def hReader : Reader U (anGod s ℂ) (Hol s) where
  input := toHol s
  total := LogHol s
  level := LogHolF s
  read := LogHolOpen s
  inc := LogHolinc s

lemma strict_hReader [Purity] : Strict (hReader s).test :=
  Reader.strict _ (fun Y => (co_qiso s Y.unop).rg) (Purity.qiso s) fun _ C _ => strict s C _ _

lemma reads_pre_hReader (C : Cell (SNC K)) (n p : ℤ) (y : C.snCell.HB (Sp.pt s) ℂ n) :
    ((hReader s).pre (GoodPair.ofSnPair _)).Reads C n p
      (C.snCell.betSh (SFT.anFunctor (Sp.pt s)) ℂ n y) ↔
      UsualF s n C p y :=
  Iff.rfl

@[implicit_reducible] def dReader (K : Type) [Field K] :
    Reader (GoodPair.openF _) (N K) (N K) where
  input := .id _
  total := Log K
  level := LogF K
  read := LogOpen K
  inc := Loginc K

include s in
lemma strict_dReader [Purity] [ToHol] : Strict (dReader K).test :=
  letI := s.charZero
  Reader.strict _ (fun _ => Cx.iso_qiso (CategoryTheory.Iso.refl _)) algebraic_open fun _ C _ => strictD s C _ _

private lemma reads_self {J R : Type*} [Category* J] [Category* R] {v : J ⥤ R}
    {X : Rᵒᵖ ⥤ Cx.{0}} (r : Reader v X X) (h : r.input = .id _)
    (D : Cell J) (n p : ℤ) (x) :
    r.Reads D n p x ↔
      ∃ z, (D.cohAlong v r.read).H n ((D.cohNat (r.inc p)).H n z) = x := by
  simp [Reader.Reads, h]

lemma reads_dReader (n p : ℤ) (x) :
    (dReader K).Reads A n p x ↔
      ∃ z, (A.cohAlong U (LogOpen K)).H n ((A.cohNat (Loginc K p)).H n z) = x :=
  reads_self _ rfl ..

lemma reads_pre_dReader (C : Cell (SNC K)) (n p : ℤ) (x) :
    ((dReader K).pre (GoodPair.ofSnPair _)).Reads C n p x ↔
      ∃ z, (C.cohAlong (SnPair.openF _) (Geo.LogOpen K)).H n
        ((C.cohNat (Geo.Loginc K p)).H n z) = x :=
  reads_self _ rfl ..

end

lemma strict_wtest [Purity] : Strict (wtest s ℂ) where
  via := qiso_wtest s ℂ
  injective w C n := strictW s C n w

private lemma from_extended {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (t : FilTest.{0} (restrictBasis P)) (D : Cell (SchFT K)) (w n : ℤ)
    (h : Injective (((Integrator.cell D).extended).hmap (t.inc w) n)) :
    Injective ((D.cohNat (t.extended.inc w)).H n) := h

private lemma ext_test : weightTest s ℂ = (basisWeight s ℂ).extended := rfl

/- Isolate definitional equalities concerning total complexes and
entrywise description when reindexing the weight test. -/
private def toTest {J : Type*} [Category* J] {X : J ⥤ Cx.{0}}
    (d : Σ Y : WDiag J, Cx.NatX X Y.tot) : FilTest X where
  target := d.1.tot
  level := d.1.dec.W
  via := d.2
  inc := d.1.dec.inc

private lemma pre_toTest {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {X : J ⥤ Cx.{0}} (Y : WDiag J) (v : Cx.NatX X Y.tot) :
    (toTest ⟨Y,v⟩).pre F = toTest ⟨Y.pre F, v.whisker F⟩ :=
  rfl

private lemma diag_ext {I : Type*} [Category* I] {X Y : WDiag I}
    (ho : ∀ i, X.obj i = Y.obj i) (ht : X.tot = Y.tot) : X = Y := by
  suffices h : WDiag.pack.obj X = WDiag.pack.obj Y from
    congrArg WDiag.unpack.obj h
  refine CategoryTheory.Functor.ext ho ?_
  intro i j f
  let : WObj.totF.Faithful := ⟨fun h => WObj.Hom.ext h⟩
  apply WObj.totF.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom ht f

private lemma pre_obj {I J : Type*} [Category* I] [Category* J]
    (F : I ⥤ J) (X : WDiag J) (i) :
    (X.pre F).obj i = X.obj (F.obj i) := rfl

private lemma pre_rg {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S : Sites.{0} J} (X : Coeffs.{0,0} S) :
    F.op ⋙ X.Rsections = (X.pre F).Rsections := rfl

private lemma pre_Rpush {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    (f.Rpush X).pre F = (f.pre F).Rpush (X.pre F) := rfl

private lemma leray_app {J : Type*} [Category* J] {S T : Sites.{0} J}
    (f : S.Map T) (X : Coeffs.{0,0} S) (i) :
    (f.leray X).app i ≍ (f.app i.unop).leray (X.obj i.unop) := by rfl

private lemma sig_ext {J : Type*} [Category* J] {X : J ⥤ Cx}
    (Y Z : WDiag J) (u : Cx.NatX X Y.tot) (v : Cx.NatX X Z.tot)
    (ho : ∀ i, Y.obj i = Z.obj i) (ht : Y.tot = Z.tot)
    (hv : ∀ i, u.app i ≍ v.app i) :
    (⟨Y,u⟩ : Σ Y : WDiag J, Cx.NatX X Y.tot) = ⟨Z,v⟩ := by
  obtain rfl := diag_ext ho ht
  exact Sigma.ext rfl (heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (hv i)))

lemma pre_weightTest {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    (f.weightTest X).pre F.op = (f.pre F).weightTest (X.pre F) := by
  change (toTest ⟨f.weights X, f.leray X⟩).pre F.op =
    toTest ⟨(f.pre F).weights (X.pre F), (f.pre F).leray (X.pre F)⟩
  refine (pre_toTest _ _ _).trans (congrArg toTest ?_)
  refine sig_ext _ _ _ _ ?_ ?_ ?_
  · intro i
    exact (pre_obj F.op (f.weights X) i).trans
      ((Coeffs.Rfil_obj _ _).trans (Coeffs.Rfil_obj _ _).symm)
  · change F.op ⋙ (f.Rpush X).Rsections = ((f.pre F).Rpush (X.pre F)).Rsections
    rw [pre_rg, pre_Rpush]
  · intro i
    exact (leray_app f X (F.op.obj i)).trans (leray_app (f.pre F) (X.pre F) i).symm

private lemma pre_test :
    (wtest s ℂ).pre (GoodPair.ofSnPair _).op = basisWeight s ℂ :=
  pre_weightTest _ (j s) (B s ℂ)

private lemma strict_ext [Mixed] [Analytic.LogPurity] :
    Strict (weightTest s ℂ) where
  via := Mixed.viaW s
  injective w D n := by
    rw [ext_test]
    exact from_extended _ D w n ((MixedLog.outcome s _).inj_W w n)

def WeightCorrect (R : Type) [CommRing R] (n : ℤ) : Prop :=
  ∀ w x, x ∈ (weightTest s R).onCoh (inside A) n w ↔
    (A.cohMapIso U (anGod s R)).hom.H n x ∈ (wtest s R).onCoh A n w

lemma weightCorrect [Purity] [Mixed] [Analytic.LogPurity]
    (n : ℤ) (C : Cell (SNC K)) (f : C.map (GoodPair.ofSnPair _) ⟶ A)
    (hf : Injective ((pull (anGod s ℂ) (image U f)).H n)) :
    WeightCorrect s A ℂ n := by
  intro w x
  rw [reflect (image U f) n _ (strict_ext s) hf, iff_of_image U f _ (strict_wtest s) n hf]
  rw [ext_test, pre_test]
  exact (basisWeight_agrees s).cell C n w _

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg
  Geom.pushCx FilTest.extended Sites.Map.weightTest Cx.Hom.H

variable {R S : Type} [CommRing R] [CommRing S]

private lemma globalMaps
    (u : ((anSites s).constants R).Hom ((anSites s).constants S)) :
    (weightTest s R).Maps (weightTest s S) u.rg :=
  (snTest_maps_hom u).extended

private lemma localMaps
    (u : ((anSites s).constants R).Hom ((anSites s).constants S)) :
    (wtest s R).Maps (wtest s S) (u.rg.whisker (U).op) :=
  (u.pre U).weightTest_maps (j s)

private lemma localTransfer
    (u : ((anSites s).constants R).Hom ((anSites s).constants S))
    (n w : ℤ) (x)
    (h : (A.cohMapIso U (anGod s R)).hom.H n x ∈ (wtest s R).onCoh A n w) :
    (A.cohMapIso U (anGod s S)).hom.H n (((inside A).cohNat u.rg).H n x)
      ∈ (wtest s S).onCoh A n w := by
  erw [Cx.Hom.H_square (cohMapIso_nat (A := A) U _ u.rg) n x]
  exact (localMaps s u).onCoh h

-- Retract as in Geo/Deligne/WeightComparison.
lemma weightCorrect_subfield (n : ℤ) (h : WeightCorrect s A ℂ n)
    {k : Type} [Field k] (σ : k →+* ℂ) :
    WeightCorrect s A k n := by
  let := σ.toAlgebra
  obtain ⟨g,hg⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr σ.injective)
  let u := Coeffs.Hom.const (anSites s) (Cx.single.map 0 σ.toAddMonoidHom)
  let v := Coeffs.Hom.const (anSites s) (Cx.single.map 0 g.toAddMonoidHom)
  intro w x
  have e : ((inside A).cohNat v.rg).H n (((inside A).cohNat u.rg).H n x) = x := by
    have e : g.toAddMonoidHom.comp σ.toAddMonoidHom = .id k :=
      congrArg LinearMap.toAddMonoidHom hg
    unfold u v
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_comp,
      ← Coeffs.Hom.rg_comp, ← Coeffs.Hom.const_comp, ← Cx.single.map_comp, e,
      Cx.single.map_id, Coeffs.Hom.const_id, Coeffs.Hom.rg_id, Cell.cohNat_id, Cx.Hom.id_H]
    rfl
  constructor
  · intro hx
    rw [← e]
    exact localTransfer s A v _ _ _ ((h w _).mp ((globalMaps s u).onCoh hx))
  · intro hx
    rw [← e]
    exact (globalMaps s v).onCoh ((h w _).mpr (localTransfer s A u _ _ _ hx))

end OAI.NumberTheory.Transcendence.PeriodRelations.Compactification
