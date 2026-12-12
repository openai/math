module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodData

/-!
# Cupping with an ordinary section

* `P.dataLeft`, `P.dataRight` describe the action of an ordinary germ
  on product data for a cochain. This works on the stalk and sections.
* When the action of a degree-zero section gives the action of an
  ordinary chain map this is preserved by `god`. (For instance:
  multiplying by a unit, multiplying by a scalar.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]
variable {p : S.pt} {U : Sh S} {i j k : ℤ}

variable (X)

def toStep : ∀ n, X.Hom (X.step n)
  | 0 => X.coact
  | n+1 => (X.coface 0).comp (toStep n)

lemma toStep_zero : X.toStep 0 = X.coact := by rw [toStep]

lemma toStep_succ (n) : X.toStep (n+1) = (X.step n).coact.comp (X.toStep n) := by
  rw [toStep, coface_zero]
  rfl

lemma coface_toStep {n} (a : Fin (n+2)) : (X.coface a).comp (X.toStep n) = X.toStep (n+1) := by
  induction n with
  | zero =>
    rw [toStep, toStep]
    fin_cases a
    · rfl
    exact X.coface_coact.symm
  | succ n ih =>
    conv => rhs; rw [toStep]
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      nth_rw 1 [toStep]
      rw [← Hom.comp_assoc, coface_coface X (Fin.zero_le a), Hom.comp_assoc, ih]
      rfl

lemma compatible_toStep (x : (X.stalk p).E i) :
    (X.cosimp.stalk p).Compatible (fun n => ((X.toStep n).app p).f i x) :=
  fun _ a => congrArg (fun f => (f.app p).f i x) (X.coface_toStep a)

lemma godProj_augment_ofZero (x : (X.stalk p).E i) :
    (X.godProj p).f i ((X.augment.app p).f i x) =
      (X.cosimp.stalk p).ofZero (((X.toStep 0).app p).f i x) := by
  change ((X.godProj p).comp _).f i x = _
  rw [X.godProj_augment, X.toStep_zero]; rfl

lemma extract_toStep (n) (x : (X.stalk p).E i) :
    (X.extractNext n p).f i (((X.toStep (n+1)).app p).f i x) =
      ((X.toStep n).app p).f i x := by
  rw [toStep_succ]
  exact Cx.Hom.congr_f (extract_coact (A := X.step n) p) _

variable {X}

namespace Pairing
variable (P : Pairing X Y Z)

lemma maps_stalkRetraction (p : S.pt) :
    (P.god.app p).Maps (P.app p)
      (X.stalkRetraction p) (Y.stalkRetraction p) (Z.stalkRetraction p) :=
  (P.maps_extract p).comp (P.cosimp.maps_π p)

lemma maps_extractNext (n : ℕ) (p : S.pt) :
    ((P.cosimp.stalk p).app (n+1)).Maps ((P.step n).app p)
      (X.extractNext n p) (Y.extractNext n p) (Z.extractNext n p) :=
  (P.step n).maps_extract p

def dataLeft (h : i+j=k) (x : (X.stalk p).E i) (y : Y.godData j p) :
    Z.godData k p :=
  Z.mkData ((P.app p).f h x (dataHead y))
    (fun n => Cx.sign (i*((n+1 : ℕ) : ℤ)) •
      ((P.step n).app p).f (by vomega) (((X.toStep n).app p).f i x) (dataTail n y))

def dataRight (h : i+j=k) (x : X.godData i p) (y : (Y.stalk p).E j) :
    Z.godData k p :=
  Z.mkData ((P.app p).f h (dataHead x) y)
    (fun n => ((P.step n).app p).f (by vomega) (dataTail n x) (((Y.toStep n).app p).f j y))

lemma dataExtract_left (h : i+j=k) (x : (X.stalk p).E i) (y : (Y.god.stalk p).E j) :
    Z.dataExtract p k ((P.god.app p).f h ((X.augment.app p).f i x) y) =
      P.dataLeft h x (Y.dataExtract p j y) := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_extract, P.maps_stalkRetraction, dataLeft, dataHead_mkData, dataHead_extract]
    exact congrArg (fun x => (P.app p).f h x ((Y.stalkRetraction p).f j y))
      (Cx.Hom.congr_f (X.stalkRetraction_augment p) x)
  · rw [dataExtract, AddMonoidHom.comp_apply, dataTail_ofTot, P.maps_godProj, godProj_augment_ofZero,
      Cx.Semi.Product.eval_left _ (X.compatible_toStep x), map_zsmul, P.maps_extractNext,
      extract_toStep]
    rfl

lemma dataExtract_right (h : i+j=k) (x : (X.god.stalk p).E i) (y : (Y.stalk p).E j) :
    Z.dataExtract p k ((P.god.app p).f h x ((Y.augment.app p).f j y)) =
      P.dataRight h (X.dataExtract p i x) y := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_extract, P.maps_stalkRetraction, dataRight, dataHead_mkData, dataHead_extract]
    exact congrArg ((P.app p).f h _) (Cx.Hom.congr_f (Y.stalkRetraction_augment p) y)
  · rw [dataExtract, AddMonoidHom.comp_apply, dataTail_ofTot, P.maps_godProj, godProj_augment_ofZero,
      Cx.Semi.Product.eval_right _ (Y.compatible_toStep y), P.maps_extractNext,
      extract_toStep]
    rfl

lemma dataEval_left (h : i+j=k) (s : (X.sectionCx U).E i) (t : (Y.cochains U).E j) (u : U p) :
    Z.dataEval U p u k ((P.onCochains U).f h ((X.intoCochains U).f i s) t) =
      P.dataLeft h ((X.sectionEval U p u).f i s) (Y.dataEval U p u j t) :=
  P.dataExtract_left h _ _

lemma dataEval_right (h : i+j=k) (s : (X.cochains U).E i) (t : (Y.sectionCx U).E j) (u : U p) :
    Z.dataEval U p u k ((P.onCochains U).f h s ((Y.intoCochains U).f j t)) =
      P.dataRight h (X.dataEval U p u i s) ((Y.sectionEval U p u).f j t) :=
  P.dataExtract_right h _ _

/-- A degree-zero local section acts as an ordinary chain map on the left. -/
def ActsLeft (e : (X.sectionCx U).E 0) (a : Y.Hom Z) : Prop :=
  ∀ p u j (y : (Y.stalk p).E j),
    (P.app p).f (zero_add j) ((X.sectionEval U p u).f 0 e) y = (a.app p).f j y

/-- A degree-zero local section acts as an ordinary chain map on the right. -/
def ActsRight (e : (Y.sectionCx U).E 0) (a : X.Hom Z) : Prop :=
  ∀ p u i (x : (X.stalk p).E i),
    (P.app p).f (add_zero i) x ((Y.sectionEval U p u).f 0 e) = (a.app p).f i x

variable {P}

lemma actsLeft_flip_iff {e : (Y.sectionCx U).E 0} {a} :
    P.flip.ActsLeft e a ↔ P.ActsRight e a := by simp [ActsLeft, ActsRight]

lemma actsLeft_of_detect {M : S.pt → ℤ → Type*} {e : (X.sectionCx U).E 0} {a : Y.Hom Z}
    (d : ∀ p j, (Z.stalk p).E j → M p j)
    (hd : ∀ W j, Function.Injective
      (fun (s : (Z.chartCx W).E j) p w => d p j ((Z.chartEval w).f j s)))
    (h : ∀ p u j (y : (Y.stalk p).E j),
      d p j ((P.app p).f (zero_add j) ((X.sectionEval U p u).f 0 e) y) =
        d p j ((a.app p).f j y)) :
    P.ActsLeft e a := by
  intro p u j y
  obtain ⟨W,w,k,rfl⟩ := U.sheets.exists_sec u
  obtain ⟨V,v,g,rfl,t,rfl⟩ := Y.chartEval_surj_over j y w
  let l : (S.yon V).Hom U := k.comp (S.yonMap g)
  have H : (P.onSection (S.yon V)).f (zero_add j) ((X.res l).f 0 e) t =
      (a.onSection (S.yon V)).f j t :=
    hd V j (funext fun p => funext fun z => h p (l p z) j _)
  exact congrArg ((Z.chartEval v).f j) H

namespace ActsLeft
variable {e : (X.sectionCx U).E 0} {a : Y.Hom Z}

lemma onSection (h : P.ActsLeft e a) (t : (Y.sectionCx U).E j) :
    (P.onSection U).f (zero_add j) e t = (a.onSection U).f j t :=
  section_ext fun p u => h p u j _

lemma sky (h : P.ActsLeft e a) :
    P.sky.ActsLeft ((X.coact.onSection U).f 0 e) a.sky := by
  apply actsLeft_of_detect (fun p j => (extract Z.stalk p).f j)
    (fun W j => (extractEval_bijective Z.stalk (S.yon W) j).1)
  intro p u j y
  rw [P.maps_extract]
  have ee := Cx.Hom.congr_f (extract_coact (A := X) p) ((X.sectionEval U p u).f 0 e)
  change (extract X.stalk p).f 0
    ((X.sky.sectionEval U p u).f 0 ((X.coact.onSection U).f 0 e)) =
      (X.sectionEval U p u).f 0 e at ee
  rw [ee, h p u j]
  exact (Cx.Hom.congr_f (a.extract_sky p) y).symm

lemma step (h : P.ActsLeft e a) (n : ℕ) :
    (P.step n).ActsLeft (((X.toStep n).onSection U).f 0 e) (a.step n) := by
  induction n with
  | zero => rw [toStep_zero]; exact h.sky
  | succ n ih =>
    rw [toStep_succ]
    exact ih.sky

lemma dataLeft (h : P.ActsLeft e a) (u : U p) (y : Y.godData j p) :
    P.dataLeft (zero_add j) ((X.sectionEval U p u).f 0 e) y = a.dataMap p j y := by
  refine data_ext (h p u j _) (fun n => ?_)
  rw [Pairing.dataLeft, dataTail_mkData, zero_mul, Cx.sign_zero, one_smul]
  exact h.step n p u _ _

lemma god (h : P.ActsLeft e a) :
    P.god.ActsLeft ((X.intoCochains U).f 0 e) a.god := by
  apply actsLeft_of_detect (fun p j => Z.dataExtract p j)
    (fun W j => (Z.dataEval_bijective (S.yon W) j).1)
  intro p u j y
  rw [a.dataExtract_god, ← h.dataLeft u]
  exact P.dataExtract_left (zero_add j) _ _

lemma onCochains (h : P.ActsLeft e a) (t : (Y.cochains U).E j) :
    (P.onCochains U).f (zero_add j) ((X.intoCochains U).f 0 e) t =
      (a.onCochains U).f j t :=
  h.god.onSection t

end ActsLeft

namespace ActsRight
variable {e : (Y.sectionCx U).E 0} {a : X.Hom Z}

lemma onSection (h : P.ActsRight e a) (s : (X.sectionCx U).E i) :
    (P.onSection U).f (add_zero i) s e = (a.onSection U).f i s :=
  section_ext fun p u => h p u i _

lemma step (h : P.ActsRight e a) (n : ℕ) :
    (P.step n).ActsRight (((Y.toStep n).onSection U).f 0 e) (a.step n) := by
  rw [← actsLeft_flip_iff, ← flip_step]
  exact (actsLeft_flip_iff.mpr h).step n

lemma dataRight (h : P.ActsRight e a) (u : U p) (x : X.godData i p) :
    P.dataRight (add_zero i) x ((Y.sectionEval U p u).f 0 e) = a.dataMap p i x :=
  data_ext (h p u i _) (fun n => h.step n p u _ _)

lemma god (h : P.ActsRight e a) :
    P.god.ActsRight ((Y.intoCochains U).f 0 e) a.god := by
  rw [← actsLeft_flip_iff]
  apply actsLeft_of_detect (fun p i => Z.dataExtract p i)
    (fun W i => (Z.dataEval_bijective (S.yon W) i).1)
  intro p u i x
  rw [a.dataExtract_god, ← h.dataRight u]
  simp only [flip_app, Cx.Pairing.flip_f_apply, zero_mul, Cx.sign_zero, one_smul]
  exact P.dataExtract_right (add_zero i) _ _

lemma onCochains (h : P.ActsRight e a) (s : (X.cochains U).E i) :
    (P.onCochains U).f (add_zero i) s ((Y.intoCochains U).f 0 e) =
      (a.onCochains U).f i s :=
  h.god.onSection s

end ActsRight

namespace DGA
variable {P : Pairing X X X} {e : X.globalCx.E 0}

lemma actsLeft (h : P.DGA e) :
    P.ActsLeft (U := Sh.const S Unit) e (.id X) :=
  fun p _ _ => (h p).one_mul

lemma actsRight (h : P.DGA e) :
    P.ActsRight (U := Sh.const S Unit) e (.id X) :=
  fun p _ _ => (h p).mul_one

lemma god (h : P.DGA e) : P.god.DGA (X.intoRsections.f 0 e) := by
  have hl := h.actsLeft.god
  have hr := h.actsRight.god
  rw [Hom.god_id] at hl hr
  intro p
  exact {
    assoc := h.assoc.god p
    cycle_one := (h p).cycle_one.map (X.augment.app p)
    one_mul := hl p () _
    mul_one := hr p () _
  }

lemma onCochains (h : P.DGA e) (U : Sh S) :
    (P.onCochains U).DGA ((X.intoCochains U).f 0 ((X.globalRes U).f 0 e)) :=
  h.god.onSection U

lemma rg (h : P.DGA e) : P.rg.DGA (X.intoRsections.f 0 e) :=
  h.god.global

lemma Rpush (h : P.DGA e) (f : Geom S T) :
    (P.Rpush f).DGA ((f.globalToPush X.god).f 0 (X.intoRsections.f 0 e)) := by
  apply DGA.push
  change P.god.DGA (((f.pushGlobalCx _).comp _).f _ _)
  rw [Geom.pushGlobal_toPush]
  exact h.god

end DGA
end Pairing
end OAI.NumberTheory.Transcendence.CxSh
