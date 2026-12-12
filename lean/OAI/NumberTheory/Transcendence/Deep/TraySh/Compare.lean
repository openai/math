module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Compare
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Trunc
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Hcell
public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
import OAI.NumberTheory.Transcendence.Geo.Katz.CellCx

/-!
# Tray comparison for sheaves

`Map.FQ`, filtered quasi-isomorphism on stalks.
As for individual trays: the general `plusBase_fq` and comparison
for evaluations at charts (see condition `UBase.Chart`), both
using `Tray.Poincare`.

In particular, in diagrams with vertical maps we can apply
`Map.FQ.bijective_hcell`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

namespace TraySh

universe w u x y

variable {S T V : Site} {f : Geom T S} {g : Geom V T} {L : ℕ∞}

section

variable {A A' : TraySh S} {B B' : TraySh T} {C : TraySh V}

namespace Map

/-- Filtered quasi-isomorphism on stalks. -/
def FQ (i : Map f A B) : Prop := ∀ z, (i.app z).FQ

lemma IsIso.fq {i : Map f A B} (hi : i.IsIso) : i.FQ :=
  fun z => (hi z).fq

lemma fq_id : (id A).FQ := id_isIso.fq

namespace FQ

variable {i : Map f A B} {j : Map g B C}

lemma comp (hj : j.FQ) (hi : i.FQ) : (j.comp i).FQ :=
  fun z => (hj z).comp (hi (g z))

lemma cancel_right (hi : i.FQ) : (j.comp i).FQ ↔ j.FQ :=
  forall_congr' (fun z => (hi (g z)).cancel_right)

lemma pre_iff {s : A'.Hom A} (h : s.FQ) : (i.pre s).FQ ↔ i.FQ :=
  forall_congr' (fun z => (h (f z)).cancel_right)

lemma pre {s : A'.Hom A} (hi : i.FQ) (h : s.FQ) : (i.pre s).FQ :=
  h.pre_iff.mpr hi

lemma post_iff {t : B.Hom B'} (h : t.FQ) : (i.post t).FQ ↔ i.FQ :=
  forall_congr' (fun z => (h z).cancel_left)

lemma post {t : B.Hom B'} (hi : i.FQ) (h : t.FQ) : (i.post t).FQ :=
  h.post_iff.mpr hi

lemma cancel_post {t : B.Hom B'} (hi : i.FQ) : (i.post t).FQ ↔ t.FQ :=
  forall_congr' (fun z => (hi z).cancel_right)

lemma truncMap (hi : i.FQ) (L : ℕ∞) : (i.truncMap (le_refl L)).FQ :=
  fun z => (hi z).cutMap L

lemma of_trunc_square {s : A.Hom A'} {t : B.Hom B'} {i' : Map f A' B'}
    (hi : i.FQ) (hs : s.IsTrunc L) (ht : t.IsTrunc L)
    (h : i.post t = i'.pre s) : i'.FQ :=
  fun z => (hi z).of_cut_square (hs (f z)).toIsCut (ht z).toIsCut
    (congrArg Tray.Hom.toFrame (congr_app h z))

lemma cx (hi : i.FQ) : i.cdga.cx.Qiso :=
  fun z => (hi z).qiso

lemma qiso {s : A.Hom A'} (hs : s.FQ) : s.cdga.cxHom.Qiso :=
  hs.cx

end FQ
end Map

/-- Chart criterion on each stalk. -/
def UBase.Chart {P : PLRingSh S} {s : A.res.Hom P} (d : UBase f s B) (L : ℕ∞) : Prop :=
  ∀ z, Tray.UBase.Chart.{w} (d.app z) L

end

/-! ## Comparison -/

section
variable [Tray.Poincare.{u}] {A : TraySh.{_, u} S}

lemma plusBase_fq (ha : A.At L) (hs : A.Safe L) :
    (A.plusBase L).FQ :=
  fun z => Tray.plusBase_fq (ha z) (hs z)

lemma plusRetract_fq (ha : A.At L) (hs : A.Safe L) (h : A.Dry) :
    (A.plusRetract ha h).FQ :=
  (plusBase_fq ha hs).pre_iff.mp (by rw [plusRetract_base]; exact Map.fq_id)

end

namespace U
variable {A : TraySh.{_, u} S}
    {P : PLRingSh.{_, x, y} S} {s : A.res.Hom P}
    {B : TraySh.{_, max u x y} T} {d : UBase f s B}
    [Tray.Poincare.{max u x y}]

lemma eval_fq (h : UBase.Chart.{max u x y} d L)
    (hb : B.At L) (hs : A.Safe L) : (eval L d).FQ := by
  intro z; rw [eval_app]
  exact Tray.U.eval_fq (h z) (hb z) (hs (f z))

lemma directEval_fq (h : UBase.Chart.{max u x y} d L)
    (hb : B.At L) (hs : A.Safe L) (hj : B.Dry) : (directEval d hb hj).FQ :=
  fun z => Tray.U.directEval_fq (h z) (hb z) (hs (f z)) (hj z)

end U

/-! ## Truncated base to plus -/

section
variable {A : TraySh S} {B : TraySh T}

/-- Base map factored over the truncation. -/
@[implicit_reducible]
def plusLift (A : TraySh S) (L : ℕ∞) : (A.trunc L).Hom (A.plus L) :=
  (A.plusBase L).truncLift (A.plus_level L)

lemma plusLift_pre (A : TraySh S) (L : ℕ∞) :
    (A.plusLift L).pre (A.toTrunc L) = A.plusBase L :=
  Map.truncLift_pre ..

lemma Map.plus_lift {L' : ℕ∞} (i : Map f A B) (h : L' ≤ L) :
    (i.plus h).pre (A.plusLift L) = (i.truncMap h).post (B.plusLift L') := by
  apply trunc_cancel.mp
  apply arrow_injective
  rw [pre_arrow, pre_arrow, pre_arrow, post_arrow, Arrow.comp_assoc, ← pre_arrow, plusLift_pre,
    Arrow.comp_assoc, ← pre_arrow, plus_base,
    ← pre_arrow (i.truncMap h), truncMap_pre,
    post_arrow, post_arrow, ← Arrow.comp_assoc, ← pre_arrow, plusLift_pre]

lemma plus_toTrunc_lift (A : TraySh S) (L : ℕ∞) :
    ((A.toTrunc L).plus (le_refl L)).pre (A.plusLift L) = (A.trunc L).plusBase L := by
  apply trunc_cancel.mp
  apply Map.arrow_injective
  rw [Map.pre_arrow, Map.pre_arrow, Arrow.comp_assoc, ← Map.pre_arrow, plusLift_pre,
    ← Map.pre_arrow, Map.plus_base, Map.post_arrow, Map.pre_arrow]
end

variable {A : TraySh.{_, u} S} {B : TraySh.{_, x} T} [Tray.Poincare.{u}]

lemma plusLift_fq (hs : A.Safe L) : (A.plusLift L).FQ := by
  apply ((A.toTrunc_isTrunc L).plus_isIso le_rfl).fq.post_iff.mp
  change (((A.toTrunc L).plus (le_refl L)).pre (A.plusLift L)).FQ
  rw [plus_toTrunc_lift]
  exact plusBase_fq (A := A.trunc L) (A.trunc_level L) ((A.toTrunc L).safe hs)

variable [Tray.Poincare.{x}]

lemma Map.plus_fq_iff (i : Map f A B) (hs : A.Safe L) :
    (i.plus (le_refl L)).FQ ↔ (i.truncMap (le_refl L)).FQ := by
  rw [← (plusLift_fq hs).pre_iff, plus_lift, (plusLift_fq (i.safe hs)).post_iff]

lemma Map.FQ.plus {i : Map f A B} (hi : i.FQ) (hs : A.Safe L) :
    (i.plus (le_refl L)).FQ :=
  (i.plus_fq_iff hs).mpr (hi.truncMap L)

end TraySh

namespace TrayCoeffs

universe w u x y
variable {I J : Type*} [Category* I] [Category* J]
variable {S T V : Sites J} {f : T.Map S} {g : V.Map T} {L : ℕ∞}

section

variable {A A' : TrayCoeffs S} {B B' : TrayCoeffs T} {C : TrayCoeffs V}

namespace Map

/-- Filtered quasi-isomorphism on stalks. -/
def FQ (i : Map f A B) : Prop := ∀ z, (i.app z).FQ

lemma IsIso.fq {i : Map f A B} (hi : i.IsIso) : i.FQ :=
  fun z => (hi z).fq

lemma fq_id : (id A).FQ := id_isIso.fq

namespace FQ

variable {i : Map f A B} {j : Map g B C}

lemma comp (hj : j.FQ) (hi : i.FQ) : (j.comp i).FQ :=
  fun z => (hj z).comp (hi z)

lemma cancel_right (hi : i.FQ) : (j.comp i).FQ ↔ j.FQ :=
  forall_congr' (fun z => (hi z).cancel_right)

lemma pre_iff {s : A'.Hom A} (h : s.FQ) : (i.pre s).FQ ↔ i.FQ :=
  forall_congr' (fun z => (h z).pre_iff)

lemma pre {s : A'.Hom A} (hi : i.FQ) (h : s.FQ) : (i.pre s).FQ :=
  h.pre_iff.mpr hi

lemma post_iff {t : B.Hom B'} (h : t.FQ) : (i.post t).FQ ↔ i.FQ :=
  forall_congr' (fun z => (h z).post_iff)

lemma post {t : B.Hom B'} (hi : i.FQ) (h : t.FQ) : (i.post t).FQ :=
  h.post_iff.mpr hi

lemma cancel_post {t : B.Hom B'} (hi : i.FQ) : (i.post t).FQ ↔ t.FQ :=
  forall_congr' (fun z => (hi z).cancel_post)

lemma truncMap (hi : i.FQ) (L : ℕ∞) : (i.truncMap (le_refl L)).FQ :=
  fun z => (hi z).truncMap L

lemma of_trunc_square {s : A.Hom A'} {t : B.Hom B'} {i' : Map f A' B'}
    (hi : i.FQ) (hs : s.IsTrunc L) (ht : t.IsTrunc L)
    (h : i.post t = i'.pre s) : i'.FQ :=
  fun z => (hi z).of_trunc_square (hs z) (ht z) (congr_app h z)

lemma cx (hi : i.FQ) : ∀ z, (i.cdga.cx.app z).Qiso :=
  fun z => (hi z).cx

lemma qiso {s : A.Hom A'} (hs : s.FQ) : s.cdga.cxHom.Qiso :=
  hs.cx

lemma reindex (hi : i.FQ) (K : I ⥤ J) : (i.reindex K).FQ :=
  fun z => hi (K.obj z)

lemma bijective_hcell {s : A.Hom A'} (hs : s.FQ) (W : Cell J) (n : ℤ) :
    Function.Bijective (s.hcell W n) := by
  rw [hcell_cxHom]
  exact hs.qiso.bijective_hcell ..

end FQ
end Map

/-- Chart criterion on each stalk. -/
def UBase.Chart {P : PLRingCoeffs S} {s : A.res.Hom P} (d : UBase f s B) (L : ℕ∞) : Prop :=
  ∀ z, TraySh.UBase.Chart.{w} (d.app z) L

end

/-! ## Comparison -/

section
variable [Tray.Poincare.{u}] {A : TrayCoeffs.{_, u} S}

lemma plusBase_fq (ha : A.At L) (hs : A.Safe L) :
    (A.plusBase L).FQ :=
  fun z => TraySh.plusBase_fq (ha z) (hs z)

lemma plusRetract_fq (ha : A.At L) (hs : A.Safe L) (h : A.Dry) :
    (A.plusRetract ha h).FQ :=
  (plusBase_fq ha hs).pre_iff.mp (by rw [plusRetract_base]; exact Map.fq_id)

end

namespace U
variable {A : TrayCoeffs.{_, u} S}
    {P : PLRingCoeffs.{_, x, y} S} {s : A.res.Hom P}
    {B : TrayCoeffs.{_, max u x y} T} {d : UBase f s B}
    [Tray.Poincare.{max u x y}]

lemma eval_fq (h : UBase.Chart.{max u x y} d L)
    (hb : B.At L) (hs : A.Safe L) : (eval L d).FQ := by
  intro z; rw [eval_app]
  exact TraySh.U.eval_fq (h z) (hb z) (hs z)

lemma directEval_fq (h : UBase.Chart.{max u x y} d L)
    (hb : B.At L) (hs : A.Safe L) (hj : B.Dry) : (directEval d hb hj).FQ :=
  fun z => TraySh.U.directEval_fq (h z) (hb z) (hs z) (hj z)

end U

/-! ## Truncated base to plus -/

section
variable {A : TrayCoeffs S} {B : TrayCoeffs T}

/-- Base map factored over the truncation. -/
@[implicit_reducible]
def plusLift (A : TrayCoeffs S) (L : ℕ∞) : (A.trunc L).Hom (A.plus L) :=
  (A.plusBase L).truncLift (A.plus_level L)

lemma plusLift_pre (A : TrayCoeffs S) (L : ℕ∞) :
    (A.plusLift L).pre (A.toTrunc L) = A.plusBase L :=
  Map.truncLift_pre ..

lemma Map.plus_lift {L' : ℕ∞} (i : Map f A B) (h : L' ≤ L) :
    (i.plus h).pre (A.plusLift L) = (i.truncMap h).post (B.plusLift L') := by
  apply trunc_cancel.mp
  apply arrow_injective
  rw [pre_arrow, pre_arrow, pre_arrow, post_arrow, Arrow.comp_assoc, ← pre_arrow, plusLift_pre,
    Arrow.comp_assoc, ← pre_arrow, plus_base,
    ← pre_arrow (i.truncMap h), truncMap_pre,
    post_arrow, post_arrow, ← Arrow.comp_assoc, ← pre_arrow, plusLift_pre]

lemma plus_toTrunc_lift (A : TrayCoeffs S) (L : ℕ∞) :
    ((A.toTrunc L).plus (le_refl L)).pre (A.plusLift L) = (A.trunc L).plusBase L := by
  apply trunc_cancel.mp
  apply Map.arrow_injective
  rw [Map.pre_arrow, Map.pre_arrow, Arrow.comp_assoc, ← Map.pre_arrow, plusLift_pre,
    ← Map.pre_arrow, Map.plus_base, Map.post_arrow, Map.pre_arrow]
end

variable {A : TrayCoeffs.{_, u} S} {B : TrayCoeffs.{_, x} T} [Tray.Poincare.{u}]

lemma plusLift_fq (hs : A.Safe L) : (A.plusLift L).FQ := by
  apply ((A.toTrunc_isTrunc L).plus_isIso le_rfl).fq.post_iff.mp
  change (((A.toTrunc L).plus (le_refl L)).pre (A.plusLift L)).FQ
  rw [plus_toTrunc_lift]
  exact plusBase_fq (A := A.trunc L) (A.trunc_level L) ((A.toTrunc L).safe hs)

variable [Tray.Poincare.{x}]

lemma Map.plus_fq_iff (i : Map f A B) (hs : A.Safe L) :
    (i.plus (le_refl L)).FQ ↔ (i.truncMap (le_refl L)).FQ := by
  rw [← (plusLift_fq hs).pre_iff, plus_lift, (plusLift_fq (i.safe hs)).post_iff]

lemma Map.FQ.plus {i : Map f A B} (hi : i.FQ) (hs : A.Safe L) :
    (i.plus (le_refl L)).FQ :=
  (i.plus_fq_iff hs).mpr (hi.truncMap L)

end TrayCoeffs
end OAI.NumberTheory.Transcendence
