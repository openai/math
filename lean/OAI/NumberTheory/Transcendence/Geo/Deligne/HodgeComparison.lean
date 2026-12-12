module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Geo.Deligne.Descent
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Filtered comparison

Node `Geo.HodgeComparison` and consequences:
* injectivity of the filtered cohomology maps, both de Rham and holomorphic;
* the unit maps at SNC are quasi-isomorphisms, also at each filtration step;
* criteria for the filtrations in terms of (algebraic or holomorphic)
  logarithmic differentials.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

open Analytic DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  Deligne.extend
  Cx.Hom.H Cell.coh

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp'

variable {K : Type} [Field K]

namespace Geo

class HodgeComparison : Prop extends AnalyticFiltered where
  inj {K : Type} [Field K] (X : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ) :
    Injective (X.incHol s i p)
  unitF {K : Type} [Field K] (s : K →+* ℂ) (p : ℤ) :
    (holFilUnit s p).Qiso

variable [HodgeComparison] (s : K →+* ℂ) (p : ℤ)

lemma qiso_holFilUnit : (holFilUnit s p).Qiso :=
  HodgeComparison.unitF s p

include s in
lemma qiso_LogToD : (LogToD K).Qiso :=
  letI : CharZero K := s.charZero
  fun X => (qiso_dRunit s X.unop.U).comp (LogOpen_qiso _)

include s in
lemma qiso_dRFunit : (dRFunit K p).Qiso :=
  fun X => ((LogComparison.hbc (.cut p) s X).qiso_iff (hbc_holFilRealize s p _)
    (dRFunit_linear K p X) (holFilUnit_linear s p X)
    (congrArg (fun f => Cx.NatX.app f X) (holFilRealize_unit s p)).symm).mpr
      (qiso_holFilUnit s p X)

end Geo

namespace Cell
open Geo

private lemma transfer_inj {A B A' B' : Type*}
    {a : A → A'} {b : B → B'} {f : A → B} {f' : A' → B'}
    (ha : Injective a) (hf' : Injective f')
    (h : ∀ x, f' (a x) = b (f x)) : Injective f :=
  fun _ _ hx => ha (hf' (by rw [h, h, hx]))

variable [HodgeComparison]

section Global

variable (X : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ)

lemma injective_incHol : Injective (X.incHol s i p) :=
  HodgeComparison.inj ..

include s in
lemma injective_incD : Injective (X.incD i p) :=
  transfer_inj ((X.hbc_cohNat_holFilRealize s p).isBC i).field_injective
    (X.injective_incHol s i p)
    (X.cohNat_H_square (holFilRealize_inc s p) i)

end Global

omit [HodgeComparison] in
private lemma injSingle {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ Cx} {Q : Cᵒᵖ ⥤ Cx}
    (α : Cx.NatX P Q) (X : C) (i : ℤ) (h : Injective (((single X).cohNat α).H i)) :
    Injective ((α.app (op X)).H i) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (Cx.iso_qiso (cohSingleIso P X) i).surjective x
  obtain ⟨y,rfl⟩ := (Cx.iso_qiso (cohSingleIso P X) i).surjective y
  rw [← Cx.square_H_apply (cohSingleIso_nat _ α X),
    ← Cx.square_H_apply (cohSingleIso_nat _ α X)] at e
  rw [h ((Cx.iso_qiso (cohSingleIso Q X) i).injective e)]

lemma injective_holFilInc (s : K →+* ℂ) (i p : ℤ) (X : SchFT K) :
    Injective (((holFilInc s p).app (op X)).H i) :=
  injSingle _ _ _ ((single X).injective_incHol s i p)

lemma injective_dRinc (s : K →+* ℂ) (i p : ℤ) (X : SchFT K) :
    Injective (((dRinc K p).app (op X)).H i) :=
  injSingle _ _ _ ((single X).injective_incD s i p)

/-! ### Algebraic criterion -/

local notation "oF" => SnPair.openF (Sp K)

section Alg

variable (A : Cell (SNC K)) (s : K →+* ℂ) (i p : ℤ)
include s

lemma qiso_cohAlong_dRFunit : (A.cohAlong oF (dRFunit K p)).Qiso :=
  A.qiso_cohAlong _ fun _ => qiso_dRFunit s p _

lemma bijective_fromLog : Bijective (A.fromLog i) :=
  A.qiso_cohAlong _ (fun _ => qiso_LogToD s _) i

lemma sn_mem_FD (x) :
    x ∈ A.snCell.FD i p ↔ ∃ y, A.fromLog i ((A.cohNat (Loginc K p)).H i y) = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := (A.qiso_cohAlong_dRFunit s p i).surjective z
    exact ⟨_, A.fromLog_inc y⟩
  · rintro ⟨y,rfl⟩
    exact A.fromLog_inc_mem_FD y

lemma fromLog_mem_FD (x) :
    A.fromLog i x ∈ A.snCell.FD i p ↔ ∃ y, (A.cohNat (Loginc K p)).H i y = x := by
  rw [sn_mem_FD _ s]
  exact exists_congr fun _ => (A.bijective_fromLog s i).injective.eq_iff

lemma injective_cohNat_Loginc : Injective ((A.cohNat (Loginc K p)).H i) :=
  transfer_inj (A.qiso_cohAlong_dRFunit s p i).injective (A.snCell.injective_incD s i p)
    (fun x => (A.fromLog_inc x).symm)

variable (B : SNC K)

lemma injective_Loginc : Injective (((Loginc K p).app (op B)).H i) :=
  injSingle _ _ _ ((single B).injective_cohNat_Loginc s i p)

lemma bijective_singleFromLog : Bijective (singleFromLog i B) :=
  (singleD i B.U).symm.bijective.comp (qiso_LogToD s (op B) i)

lemma sn_single_mem_FD (x) :
    x ∈ (single B.U).FD i p ↔
      ∃ y, singleFromLog i B (((Loginc K p).app (op B)).H i y) = x := by
  constructor
  · rw [single_mem_FD]
    rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (qiso_dRFunit s p (op B) i).surjective z
    exact ⟨y, (singleD i B.U).injective ((singleFromLog_inc i B y).trans hz)⟩
  · rintro ⟨y,rfl⟩
    exact singleFromLog_inc_mem_FD i B y

lemma singleFromLog_mem_FD (x) :
    singleFromLog i B x ∈ (single B.U).FD i p ↔
      ∃ y, ((Loginc K p).app (op B)).H i y = x := by
  rw [sn_single_mem_FD s]
  exact exists_congr fun _ => (bijective_singleFromLog s i B).injective.eq_iff

end Alg

/-! ### Holomorphic criterion -/

section Hol

omit [HodgeComparison] in
private lemma reparam {Y Z V T : Type*} {a : Y → Z} {b : V → T}
    {f : Y → V} {g : Z → T}
    (ha : Surjective a) (hb : Injective b) (h : ∀ y, g (a y) = b (f y)) (x) :
    (∃ z, g z = b x) ↔ ∃ y, f y = x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := ha z
    exact ⟨y,hb ((h y).symm.trans hz)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,h y⟩

variable (A : Cell (SNC K)) (s : K →+* ℂ) (i p : ℤ)

lemma qiso_cohAlong_holFilUnit : (A.cohAlong oF (holFilUnit s p)).Qiso :=
  A.qiso_cohAlong _ fun _ => qiso_holFilUnit s p _

omit [HodgeComparison] in
private lemma cohAlong_holFilUnit (x) :
    (A.snCell.cohNat (holFilInc s p)).H i ((A.cohAlong oF (holFilUnit s p)).H i x) =
      (A.snCell.cohNat (holUnit s)).H i ((A.cohAlong oF (LogHolOpen s)).H i
        ((A.cohNat (LogHolinc s p)).H i x)) := by
  rw [← AddMonoidHom.comp_apply ((A.cohAlong oF _).H i), ← Cx.Hom.comp_H, cohAlong_pre]
  refine Cx.square_H_apply ?_ x
  rw [cohAlong_post, cohAlong_post]
  exact congrArg (A.cohAlong oF) (holFilInc_unit s p)

lemma injective_cohNat_LogHolinc : Injective ((A.cohNat (LogHolinc s p)).H i) :=
  transfer_inj (b := fun z => (A.snCell.cohNat (holUnit s)).H i
    ((A.cohAlong oF (LogHolOpen s)).H i z))
    (A.qiso_cohAlong_holFilUnit s p i).injective
    (A.snCell.injective_incHol s i p) (A.cohAlong_holFilUnit s i p)

lemma sn_mem_F {x : A.snCell.HB (Sp.pt s) ℂ i} {z} (h : Zig x z) :
    x ∈ A.snCell.F s i p ↔ ∃ y,
      (A.cohAlong oF (LogHolOpen s)).H i ((A.cohNat (LogHolinc s p)).H i y) =
        (A.snCell.cohNat (toHol s)).H i z := by
  rw [mem_F_holBet, holBet_eq _ _ _ h, holVia_eq]
  exact reparam (A.qiso_cohAlong_holFilUnit s p i).surjective
    (A.snCell.qiso_cohNat_holUnit s (fun a => inferInstanceAs (Smooth (A.X a).U.π)) i).injective
    (f := fun y => (A.cohAlong oF (LogHolOpen s)).H i ((A.cohNat (LogHolinc s p)).H i y))
    (A.cohAlong_holFilUnit s i p) _

lemma injective_LogHolinc (B : SNC K) : Injective (((LogHolinc s p).app (op B)).H i) :=
  injSingle _ _ _ ((single B).injective_cohNat_LogHolinc s i p)

lemma single_mem_F (X : SchFT K)
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i X x) z) :
    x ∈ (single X).F s i p ↔ ∃ y,
      ((holFilInc s p).app (op X)).H i y = ((holVia s).app (op X)).H i z := by
  obtain ⟨z, rfl⟩ := (Cx.iso_qiso (cohSingleIso (anGod s ℂ) X) i).surjective z
  rw [mem_F_holBet, holBet_eq _ _ _ ((zig_single_iff X x z).mpr h),
    ← Cx.square_H_apply (cohSingleIso_nat _ (holVia s) X)]
  exact (reparam (Cx.iso_qiso (cohSingleIso (holFil s p) X) i).surjective
    (Cx.iso_qiso (cohSingleIso (holExt s) X) i).injective
    (Cx.square_H_apply (cohSingleIso_nat _ (holFilInc s p) X).symm) _).symm

omit [HodgeComparison] in
private lemma snHol (B : SNC K) (y) :
    ((holFilInc s p).app (op B.U)).H i (((holFilUnit s p).snAt B).H i y) =
      ((holUnit s).app (op B.U)).H i
        (((LogHolOpen s).snAt B).H i (((LogHolinc s p).app (op B)).H i y)) := by
  have h := congrArg (fun f => Cx.NatX.snAt f B) (holFilInc_unit s p)
  simp only [Cx.NatX.snAt_comp] at h
  rw [Cx.square_H_apply h]
  congr 1
  change (Cx.Hom.H (Cx.Hom.comp ((LogHolOpen s).snAt B) _) i) y = _
  rw [Cx.Hom.comp_H]; rfl

lemma sn_single_mem_F (B : SNC K)
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i B.U x) z) :
    x ∈ (single B.U).F s i p ↔ ∃ y,
      ((LogHolOpen s).snAt B).H i (((LogHolinc s p).app (op B)).H i y) =
        ((toHol s).app (op B.U)).H i z := by
  erw [single_mem_F _ _ _ _ h, holVia, Cx.NatX.comp_app, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]
  exact reparam (a := ((holFilUnit s p).snAt B).H i)
    (f := fun y => ((LogHolOpen s).snAt B).H i (((LogHolinc s p).app (op B)).H i y))
    (qiso_holFilUnit s p (op B) i).surjective (qiso_holUnit s B.U i).injective
    (snHol s i p B) _

end Hol

/-! ### The projective case (no log structure) -/

end Cell

namespace Cx.NatX

lemma snAt_square {P : (SNC K)ᵒᵖ ⥤ Cx} {P' : (SNC K)ᵒᵖ ⥤ Cx}
    {Q : (SchFT K)ᵒᵖ ⥤ Cx} {Q' : (SchFT K)ᵒᵖ ⥤ Cx}
    {a : NatX P P'} {b : NatX Q Q'}
    {c : NatX P (Deligne.restrictBasis Q)}
    {d : NatX P' (Deligne.restrictBasis Q')}
    (h : d.comp a = (Deligne.restrictMap b).comp c) (B : SNC K) :
    (d.snAt B).comp (a.app (op B)) =
      (b.app (op B.U)).comp (c.snAt B) :=
  congrArg (fun f => NatX.snAt f B) h

lemma qiso_snAt {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SchFT K)ᵒᵖ ⥤ Cx}
    {c : NatX P (Deligne.restrictBasis Q)} {B : SNC K}
    (h : (c.app (op B)).Qiso) : (c.snAt B).Qiso :=
  h

end Cx.NatX

namespace Cell
open Geo

variable (s : K →+* ℂ) (i p : ℤ) (B : SNC K)

lemma logHol_inc_open (y) :
    ((LogHolOpen s).snAt B).H i (((LogHolinc s p).app (op B)).H i y) =
      ((Holinc s p).app (op B.U)).H i
        (((logHolOpen (derivedF p) s).snAt B).H i y) :=
  Cx.square_H_apply (Cx.NatX.snAt_square (logHolMap_open s (incF p)) B) y

lemma log_inc_open (y) :
    ((LogOpen K).snAt B).H i (((Loginc K p).app (op B)).H i y) =
      ((Ninc K p).app (op B.U)).H i (((logsOpen (derivedF p) K).snAt B).H i y) :=
  Cx.square_H_apply (Cx.NatX.snAt_square (logsMap_open (incF p)) B) y

private lemma inj_reparam {Y Y' V V' : Type*} {a : Y → Y'} {b : V → V'}
    {f : Y → V} {f' : Y' → V'}
    (ha : Surjective a) (hb : Injective b) (hf : Injective f)
    (h : ∀ y, b (f y) = f' (a y)) :
    Injective f' := by
  intro x y e
  obtain ⟨x,rfl⟩ := ha x
  obtain ⟨y,rfl⟩ := ha y
  rw [← h, ← h] at e
  rw [hf (hb e)]

variable [HodgeComparison]

lemma no_log_mem_F [IsIso B.j]
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i B.U x) z) :
    x ∈ (single B.U).F s i p ↔ ∃ y,
      ((Holinc s p).app (op B.U)).H i y = ((toHol s).app (op B.U)).H i z := by
  rw [sn_single_mem_F _ _ _ _ h]
  simp only [logHol_inc_open]
  symm
  exact (Cx.NatX.qiso_snAt (logHolOpen_qiso_of_isIso (derivedF p) s B) i).surjective.exists

include s in
lemma no_log_mem_FD [IsIso B.j] (x) :
    x ∈ (single B.U).FD i p ↔ ∃ y,
      ((dRunit K).app (op B.U)).H i (((Ninc K p).app (op B.U)).H i y) =
        singleD i B.U x := by
  rw [sn_single_mem_FD s]
  symm
  refine ((Cx.NatX.qiso_snAt (logsOpen_qiso_of_isIso (derivedF p) B) i).surjective.exists).trans ?_
  exact exists_congr fun y => by rw [← log_inc_open, ← singleFromLog_eq,
    (singleD i B.U).injective.eq_iff]

lemma no_log_inj_Hol [IsIso B.j] : Injective (((Holinc s p).app (op B.U)).H i) :=
  inj_reparam
    (Cx.NatX.qiso_snAt (logHolOpen_qiso_of_isIso (derivedF p) s B) i).surjective
    (Cx.NatX.qiso_snAt (logHolOpen_qiso_of_isIso derived s B) i).injective
    (injective_LogHolinc s i p B) (logHol_inc_open s i p B)

include s in
lemma no_log_inj_N [IsIso B.j] : Injective (((Ninc K p).app (op B.U)).H i) :=
  inj_reparam
    (Cx.NatX.qiso_snAt (logsOpen_qiso_of_isIso (derivedF p) B) i).surjective
    (Cx.NatX.qiso_snAt (logsOpen_qiso_of_isIso derived B) i).injective
    (injective_Loginc s i p B) (log_inc_open i p B)

variable (X : SchFT K) [Smooth X.π] [IsProjective X.π]

lemma projective_mem_F
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i X x) z) :
    x ∈ (single X).F s i p ↔ ∃ y,
      ((Holinc s p).app (op X)).H i y = ((toHol s).app (op X)).H i z :=
  no_log_mem_F s i p (SnPair.compact X) h

include s in
lemma projective_mem_FD (x) :
    x ∈ (single X).FD i p ↔ ∃ y,
      ((dRunit K).app (op X)).H i (((Ninc K p).app (op X)).H i y) = singleD i X x :=
  no_log_mem_FD s i p (SnPair.compact X) x

lemma injective_Holinc : Injective (((Holinc s p).app (op X)).H i) :=
  no_log_inj_Hol s i p (SnPair.compact X)

include s in
lemma injective_Ninc : Injective (((Ninc K p).app (op X)).H i) :=
  no_log_inj_N s i p (SnPair.compact X)

end Cell
end OAI.NumberTheory.Transcendence
