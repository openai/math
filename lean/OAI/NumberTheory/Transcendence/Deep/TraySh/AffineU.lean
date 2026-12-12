module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Pin
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Fil
public import OAI.NumberTheory.Transcendence.Geo.Log.Eval
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum

/-!
# Affine U

This is U of **global prelog sections** (not global sections of
sheaf-U). It lets us represent classes with small denominators,
by explicit and enumerable cocycles.

* `glob` the tray, `complex` underlying complex, `into` map to RΓ of sheaf-U.
* `eval` to de Rham (factors through `into`, and even through the
  complex of global forms via `evalSec`).
* Compatibility across diagrams (`pull`) and filtered versions.
* `Theorem` specifies when affine U captures all generic classes,
  for use in the algorithm of paper 1.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Coeffs.Arrow
variable {J : Type*} [Category* J] {S T : Sites J}
variable {A A' : Coeffs (Pin.sites J)} {B : Coeffs S} {C : Coeffs T}

def sendSec (a : A.Arrow B) : Cx.NatX A.pinned B.globalCx :=
  a.global.comp A.pinFill

lemma sendSec_eval (a : A.Arrow B) (i : J) (x) :
    ((B.obj i).globalEval x).comp (a.sendSec.app (.op i)) = (a.app i).app x := rfl

def send (a : A.Arrow B) : Cx.NatX A.pinned B.Rsections :=
  B.intoRsections.comp a.sendSec

lemma send_eq (a : A.Arrow B) :
    a.send = a.rg.comp (A.intoRsections.comp A.pinFill) := by
  rw [send, sendSec, ← Cx.NatX.comp_assoc, a.intoRsections, Cx.NatX.comp_assoc]

lemma send_post (b : B.Arrow C) (a : A.Arrow B) :
    (b.comp a).send = b.rg.comp a.send := by
  rw [send_eq, send_eq, rg_comp, Cx.NatX.comp_assoc]

lemma send_pre (a' : A'.Arrow B) (p : A.Arrow A') :
    (a'.comp p).send = a'.send.comp p.pinned := by
  rw [send, sendSec, global_comp, Cx.NatX.comp_assoc, pinFill, send, sendSec]; rfl

lemma send_square {p : A.Arrow A'} {a : A.Arrow B}
    {a' : A'.Arrow C} {b : B.Arrow C} (s : b.comp a = a'.comp p) :
    b.rg.comp a.send = a'.send.comp p.pinned := by
  rw [← send_post, s, send_pre]

lemma sendSec_square {p : A.Arrow A'} {a : A.Arrow B}
    {a' : A'.Arrow C} {b : B.Arrow C} (s : b.comp a = a'.comp p) :
    b.global.comp a.sendSec = a'.sendSec.comp p.pinned := by
  rw [sendSec, ← Cx.NatX.comp_assoc, ← global_comp, s,
    global_comp, Cx.NatX.comp_assoc, pinFill]; rfl

lemma chain2 {W X Y Z U V : Sites J}
    {L : Coeffs W} {M : Coeffs X} {N : Coeffs Y}
    {L' : Coeffs Z} {M' : Coeffs U} {N' : Coeffs V}
    {a : L.Arrow M} {b : M.Arrow N} {a' : L'.Arrow M'} {b' : M'.Arrow N'}
    {x : L.Arrow L'} {y : M.Arrow M'} {z : N.Arrow N'}
    (s : y.comp a = a'.comp x) (t : z.comp b = b'.comp y) :
    z.comp (b.comp a) = (b'.comp a').comp x := by
  rw [← comp_assoc, t, comp_assoc, s, comp_assoc]
end Coeffs.Arrow

namespace Deep.AffineU

open Period LogFam

universe u v
variable {J : Type u} [Category.{v} J] {k l : Type} [CommRing k] [CommRing l]

variable (F : J ⥤ Families k) (L : ℕ∞)

abbrev pinned := (chart F).pin.UB L

def glob (i : J) : Tray := ((pinned F L).obj i).stalk Pin.pt

lemma valid (i : J) :
    (PDBase.basic k).Valid (((chart F).app i).sections) :=
  (chart F).pin.valid_basic i Pin.pt

lemma glob_eq (i : J) : glob F L i = (valid F i).univ L := rfl

abbrev complex := (pinned F L).cdga.cx.pinned

abbrev fil (n : ℕ) := ((pinned F L).fil n).cx.pinned

def move {i j : J} (f : i ⟶ j) : (glob F L j).Hom (glob F L i) :=
  ((pinned F L).move f).app Pin.pt

lemma move_sq {i j : J} (f : i ⟶ j) :
    (F.map f).hom.pl.sections.comp ((chart F).app j).sections =
      ((chart F).app i).sections.comp (Prelog.unitsMap (.id _)).bundle :=
  congrArg PLRingSh.Chart.sections ((chart F).naturality f)

lemma move_eq {i j : J} (f : i ⟶ j) :
    move F L f =
      (valid F j).map (valid F i) le_rfl (PDBase.basic_map (.id _))
        (F.map f).hom.pl.sections (move_sq F f) :=
  rfl

lemma complex_obj (i : Jᵒᵖ) : (complex F L).obj i = (glob F L i.unop).cx := rfl

lemma fil_obj (n : ℕ) (i : Jᵒᵖ) :
    (fil F L n).obj i = ((glob F L i.unop).fil n).cx := rfl

lemma complex_map {i j : Jᵒᵖ} (f : i ⟶ j) :
    ((complex F L).map f) = (move F L f.unop).cx := rfl

lemma fil_map (n : ℕ) {i j : Jᵒᵖ} (f : i ⟶ j) :
    ((fil F L n).map f) = (move F L f.unop).fil n := rfl

def inc (n : ℕ) : Cx.NatX (fil F L n) (complex F L) :=
  ((pinned F L).fil n).ι.arrow.pinned

lemma inc_app (n : ℕ) (i : Jᵒᵖ) :
    (inc F L n).app i = ((glob F L i.unop).fil n).ι := rfl

section

variable {F} {G : J ⥤ Families l} (φ : k →+* l)
    (m : DMap G F (LogSch.unitsMap (Sp.map φ)))

abbrev pullPin :=
  (chart F).UBmapPin (chart G) (le_refl L) φ m.plsMap (chart_fam φ m)

def pullTray (i : J) : (glob F L i).Hom (glob G L i) :=
  ((pullPin L φ m).app i).app Pin.pt

lemma pullTray_sq (i : J) :
    (m.app i).hom.pl.sections.comp ((chart F).app i).sections =
      ((chart G).app i).sections.comp (Prelog.unitsMap φ).bundle :=
  congrArg (fun c => (PLRingCoeffs.Chart.app c i).sections) (chart_fam φ m)

lemma pullTray_eq (i : J) :
    pullTray L φ m i =
      (valid F i).map (valid G i) le_rfl (PDBase.basic_map φ)
        (m.app i).hom.pl.sections (pullTray_sq φ m i) :=
  rfl

def pull : Cx.NatX (complex F L) (complex G L) :=
  (pullPin L φ m).cdga.cx.pinned

def pullFil (n : ℕ) : Cx.NatX (fil F L n) (fil G L n) :=
  ((pullPin L φ m).fil n).pinned

lemma pull_app (i : Jᵒᵖ) : (pull L φ m).app i = (pullTray L φ m i.unop).cx := rfl

lemma pullFil_app (n : ℕ) (i : Jᵒᵖ) :
    (pullFil L φ m n).app i = (pullTray L φ m i.unop).fil n := rfl

lemma pull_inc (n : ℕ) :
    (pull L φ m).comp (inc F L n) = (inc G L n).comp (pullFil L φ m n) := rfl

end

abbrev unpin := (chart F).UBfromPin L

def germ (i : J) (x) : (glob F L i).Hom ((((chart F).UB L).obj i).stalk x) :=
  ((unpin F L).app i).app x

lemma germ_eq (i : J) (x) :
    germ F L i x =
      (valid F i).map ((chart F).valid_basic i x) le_rfl (PDBase.basic_map (.id _))
        ((PLRingSh.Chart.sectionsChart (F.obj i).total.PL).stalk x) rfl :=
  rfl

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
 TraySh.U TraySh.U.map

def into : Cx.NatX (complex F L) ((chart F).UB L).cdga.cx.Rsections :=
  (unpin F L).cdga.cx.send

def intoFil (n : ℕ) :
    Cx.NatX (fil F L n) (((chart F).UB L).fil n).cx.Rsections :=
  ((unpin F L).fil n).send

lemma into_inc (n : ℕ) :
    (into F L).comp (inc F L n) =
      (((chart F).UB L).fil n).ι.arrow.rg.comp (intoFil F L n) :=
  (Coeffs.Arrow.send_square ((unpin F L).cdga.cx.ι_restrict
    ((unpin F L).mapsTo_fil n))).symm

variable {F} {G : J ⥤ Families l}

section
variable (φ : k →+* l) (m : DMap G F (LogSch.unitsMap (Sp.map φ)))

lemma unpin_nat :
    (famU φ m (le_refl L)).cdga.cx.comp (unpin F L).cdga.cx =
      (unpin G L).cdga.cx.comp (pullPin L φ m).cdga.cx :=
  congrArg (fun a => (TrayCoeffs.Arrow.cdga a).cx)
    ((chart F).UBmap_fromPin _ (le_refl L) _ _ (chart_fam φ m))

lemma into_nat :
    (famU φ m (le_refl L)).cdga.cx.rg.comp (into F L) =
      (into G L).comp (pull L φ m) :=
  Coeffs.Arrow.send_square (unpin_nat L φ m)

lemma intoFil_nat (n : ℕ) :
    ((famU φ m (le_refl L)).fil n).rg.comp (intoFil F L n) =
      (intoFil G L n).comp (pullFil L φ m n) :=
  Coeffs.Arrow.send_square (Coeffs.Arrow.restrict_square (unpin_nat L φ m))

end

/-! ## Evaluation -/

variable {L} (h : Permits F) (ha : h.baseTray.At L)

abbrev forms : ((chart F).UB L).cdga.cx.Arrow (coeffs F) :=
  (h.basicFull ha).cdga.cx

lemma forms_mapsTo (n : ℕ) :
    (forms h ha).MapsTo (((chart F).UB L).fil n) ((coeffs F).cut n) := by
  change ((h.basicFull ha).cdga.cx).MapsTo _ ((diffs F).cdga.cx.cut n)
  rw [← h.fil_eq_cut n]
  exact (h.basicFull ha).mapsTo_fil n

abbrev formsFil (n : ℕ) := (forms h ha).restrict (forms_mapsTo h ha n)

def evalSec : Cx.NatX (complex F L) (coeffs F).globalCx :=
  ((forms h ha).comp (unpin F L).cdga.cx).sendSec

lemma evalSec_eval (i : J) (x) :
    (((coeffs F).obj i).globalEval x).comp ((evalSec h ha).app (.op i)) =
      (((h.basicFull ha).app i).app x).cx.comp (germ F L i x).cx := by
  exact Coeffs.Arrow.sendSec_eval ((forms h ha).comp (unpin F L).cdga.cx) i x

def eval : Cx.NatX (complex F L) (DR F) :=
  ((forms h ha).comp (unpin F L).cdga.cx).send

lemma eval_sec :
    eval h ha = (coeffs F).intoRsections.comp (evalSec h ha) := rfl

lemma eval_into :
    eval h ha = (h.basicFull ha).cdga.cx.rg.comp (into F L) :=
  Coeffs.Arrow.send_post (forms h ha) _

def evalFilSec (n : ℕ) :
    Cx.NatX (fil F L n) ((coeffs F).cut n).cx.globalCx :=
  ((formsFil h ha n).comp ((unpin F L).fil n)).sendSec

def evalFil (n : ℕ) : Cx.NatX (fil F L n) (DRF F n) :=
  ((formsFil h ha n).comp ((unpin F L).fil n)).send

lemma evalFil_sec (n : ℕ) :
    evalFil h ha n =
      ((coeffs F).cut n).cx.intoRsections.comp (evalFilSec h ha n) := rfl

lemma evalFil_into (n : ℕ) :
    evalFil h ha n = (formsFil h ha n).rg.comp (intoFil F L n) :=
  Coeffs.Arrow.send_post _ _

abbrev cform := (forms h ha).comp (unpin F L).cdga.cx

abbrev cformFil (n : ℕ) := (formsFil h ha n).comp ((unpin F L).fil n)

lemma cform_inc (n : ℕ) :
    ((coeffs F).cut n).ι.arrow.comp (cformFil h ha n) =
      (cform h ha).comp ((pinned F L).fil n).ι.arrow :=
  Coeffs.Arrow.chain2 (Coeffs.Arrow.ι_restrict ..) (Coeffs.Arrow.ι_restrict ..)

lemma evalSec_inc (n : ℕ) :
    (evalSec h ha).comp (inc F L n) =
      ((coeffs F).cut n).ι.global.comp (evalFilSec h ha n) :=
  (Coeffs.Arrow.sendSec_square (cform_inc h ha n)).symm

attribute [local irreducible] CxSh.Hom.rg
lemma eval_inc (n : ℕ) :
    (eval h ha).comp (inc F L n) =
      (drInc F n).comp (evalFil h ha n) := by
  change _ = ((coeffs F).cut n).ι.rg.comp (evalFil h ha n)
  rw [← Coeffs.Hom.rg_arrow]
  exact (Coeffs.Arrow.send_square (cform_inc h ha n)).symm

variable (g : Permits G) (ga : g.baseTray.At L)
variable (φ : k →+* l) (m : DMap G F (LogSch.unitsMap (Sp.map φ)))

lemma forms_nat :
    m.coeffArrow.comp (forms h ha) =
      (forms g ga).comp (famU φ m (le_refl L)).cdga.cx := by
  have e : (omegaMap h g φ m).arrow.comp (h.basicFull ha).arrow =
      (g.basicFull ga).arrow.comp (famU φ m (le_refl L)).arrow := by
    rw [← TrayCoeffs.Map.pre_arrow, ← TrayCoeffs.Map.post_arrow]
    exact congrArg _ (h.basicFull_nat ha g le_rfl φ m.allows (chart_fam φ m) ga)
  exact congrArg (fun a => a.cdga.cx) e

lemma cform_nat :
    m.coeffArrow.comp (cform h ha) =
      (cform g ga).comp (pullPin L φ m).cdga.cx :=
  Coeffs.Arrow.chain2 (unpin_nat L φ m) (forms_nat h ha g ga φ m)

lemma evalSec_nat :
    m.coeffArrow.global.comp (evalSec h ha) =
      (evalSec g ga).comp (pull L φ m) :=
  Coeffs.Arrow.sendSec_square (cform_nat h ha g ga φ m)

lemma eval_nat :
    m.dr.comp (eval h ha) =
      (eval g ga).comp (pull L φ m) :=
  Coeffs.Arrow.send_square (cform_nat h ha g ga φ m)

lemma cformFil_nat (n : ℕ) :
    (m.coeffArrow.restrict (Coeffs.cut.mapsTo _ n)).comp (cformFil h ha n) =
      (cformFil g ga n).comp ((pullPin L φ m).fil n) :=
  Coeffs.Arrow.chain2 (y := (famU φ m (le_refl L)).fil n)
    (Coeffs.Arrow.restrict_square (unpin_nat L φ m))
    (Coeffs.Arrow.restrict_square (forms_nat h ha g ga φ m))

lemma evalFilSec_nat (n : ℕ) :
    (m.coeffArrow.restrict (Coeffs.cut.mapsTo _ n)).global.comp (evalFilSec h ha n) =
      (evalFilSec g ga n).comp (pullFil L φ m n) :=
  Coeffs.Arrow.sendSec_square (cformFil_nat h ha g ga φ m n)

set_option maxHeartbeats 1200000 in
lemma evalFil_nat (n : ℕ) :
    (m.drF n).comp (evalFil h ha n) =
      (evalFil g ga n).comp (pullFil L φ m n) :=
  Coeffs.Arrow.send_square (cformFil_nat h ha g ga φ m n)

/-! ## Comparison on good charts -/

open scoped nonZeroDivisors

abbrev RatPull (X : J ⥤ Families ℤ) (Y : J ⥤ Families ℚ) :=
  DMap Y X (LogSch.unitsMap (Sp.map (algebraMap ℤ ℚ)))

/-- The affine-global condition for passing from integral to generic U:
affine target, rationalization on global functions,
strictness from source global log sections to target stalks. -/
structure Fit {S T : LogSch} (f : T ⟶ S) : Prop where
  affine : IsAffine T.X
  loc :
    letI := f.pl.sections.ring.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid S.PL.sections.A (ℤ⁰)) T.PL.sections.A
  strict : ((PLRingSh.Chart.sectionsChart S.PL).pull f).IsStrict

structure Compared {X : J ⥤ Families ℤ} {Y : J ⥤ Families ℚ}
    (p : RatPull X Y)
    (g : Permits Y) (N : ℕ) (ga : g.baseTray.At N) (i : J) : Prop where
  hbc [((complex X N).obj (.op i)).Scalar ℤ] [((DR Y).obj (.op i)).Scalar ℚ] :
    (((eval g ga).comp (pull N _ p)).app (.op i)).HBC (algebraMap ℤ ℚ)
  hbcFil (n : ℕ) [((fil X N n).obj (.op i)).Scalar ℤ]
      [((DRF Y n).obj (.op i)).Scalar ℚ] :
    (((evalFil g ga n).comp (pullFil N _ p n)).app (.op i)).HBC (algebraMap ℤ ℚ)

/-- For fixed diagram-index universes: affine U calculates generic de Rham
after rationalization (also filtered). The condition `ga` says forms
are already concentrated in degrees < N. -/
def Theorem : Prop :=
  ∀ {J : Type u} [Category.{v} J] {X : J ⥤ Families ℤ} {Y : J ⥤ Families ℚ}
    (p : RatPull X Y) (g : Permits Y) (N : ℕ) (ga : g.baseTray.At N)
    (i : J), (diffs Y).GoodBase (chart Y) → Fit (p.app i).hom →
    Compared p g N ga i

end Deep.AffineU
end OAI.NumberTheory.Transcendence
