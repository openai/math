module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.AffineU
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Excellent
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CoverSites
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.Bounded
import OAI.NumberTheory.Transcendence.Geo.Log.VB

/-! # Universal tray on certificate diagrams -/

@[expose] public section
noncomputable section


attribute [local irreducible]
  OAI.NumberTheory.Transcendence.TraySh.U OAI.NumberTheory.Transcendence.TraySh.U.map

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Deep Deep.Period LogFam LogSch

variable {I : Type} [SmallCategory I]

section
variable {k : Type} [CommRing k]

lemma UB_move_iso {F : I ⥤ Families k} (L : ℕ∞) {i j} (a : i ⟶ j)
    (h : (F.map a).hom.IsStrict) (op : IsOpenImmersion (F.map a).hom.hom) :
    (((chart F).UB L).move a).IsIso := by
  refine TraySh.U.map_isIso L _ _ (TrayCoeffs.uSquare (chart F).valid_basic.boundary a) ?_ ?_
  · exact fun _ => Tray.Hom.id_isIso
  · exact fun x => PLRing.Hom.IsIso.of_strict
      ((F.obj j).total.isLog _) ((F.obj i).total.isLog _) (h x)
      (ConcreteCategory.bijective_of_isIso ((F.map a).hom.hom.stalkMap x))

lemma UB_fil_pull {F : I ⥤ Families k} (L : ℕ∞) (p : ℕ) {i j} (a : i ⟶ j)
    (h : (F.map a).hom.IsStrict) (op : IsOpenImmersion (F.map a).hom.hom) :
    ((((chart F).UB L).fil p).cx.map a).IsPull :=
  fun x n => (UB_move_iso L a h op x).toIsoFrame.fil_bijective p n

private lemma level {F : I ⥤ Families k} (g : Permits F)
    (h : ∀ i x, (F.obj i).diff.omega.FreeAt x (Fin ((F.obj i).π.hom.rdim x)))
    {L : ℕ} (lt : ∀ i x, (F.obj i).π.hom.rdim x < L) : g.baseTray.At L := by
  refine g.baseTray_at.mpr fun i x n hn => (h i x).genAt.isLE n ?_
  rw [Nat.card_fin]
  have := lt i x
  omega

end

namespace Frame

attribute [local instance] DivisorFacts.assemblyStep

variable (F : Frame I)

lemma fit {i} (e : F.Excellent i) : AffineU.Fit (F.generic.app i).hom :=
  ⟨e.bar, e.loc, e.strict⟩

private lemma boundary (i) :
    (F.lb.obj i).Boundary (F.sn i).some.D := by
  let l := (F.sn i).some
  refine ⟨l.snc, ?_⟩
  change Eq (α := PrelogSh (F.B.obj i).X.𝒪)
    (divisorial (F.B.obj i).X (Set.range (F.j.app i).hom)).log (ofDivisors l.D).log
  rw [show Set.range (F.j.app i).hom = {x | ∀ k, x ∉ (l.D k).support} from Set.ext l.range]
  exact DivisorFacts.equal l.snc

lemma goodBase : (diffs F.lb).GoodBase (chart F.lb) :=
  unitsChart_fam_good (fun i => (F.boundary i).hasCoord)

lemma permitsB : Permits F.lb := F.goodBase.allowsBase
lemma permitsU : Permits F.lu := permits_units F.U

variable {F} {L : ℕ}

lemma Room.atB (h : F.Room L) : F.permitsB.baseTray.At L :=
  level F.permitsB (fun i => (F.boundary i).freeAt) h.2.1

lemma Room.atU (h : F.Room L) : F.permitsU.baseTray.At L :=
  level F.permitsU (fun i x => (F.lu.obj i).freeAt_of_strict
    (.of_forall (unitsMap_strict (F.U.obj i).π))
    ((F.U.obj i).π.smoothAt x)) h.2.2

variable (F)

/-- Sheaf universal tray of the model. -/
abbrev tray (L : ℕ) := (chart F.lm).UB L

abbrev trayFil (L p : ℕ) := ((F.tray L).fil p).cx

lemma Cech.descent [CoverDescent.{0}] {J : Type} [SmallCategory J]
    {ι : Type} [LinearOrder ι] [Fintype ι]
    {F : Frame (J × Cube ι)} (h : F.Cech) (L p : ℕ) (A : Cell J) :
    (Cell.pull (F.trayFil L p).Rsections (punchAug (𝟭 _) A)).Qiso :=
  CoverDescent.qiso h.M (F.trayFil L p)
    (fun j a => UB_fil_pull (F := F.lm) L p _ (h.strict_lm j a) ((h.M j).1 a)) A

attribute [local irreducible]
  CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

abbrev logF (p : ℕ) := DRF F.lb p

abbrev openSec := (coeffs F.lu).globalCx

abbrev chartFil (L p : ℕ) := AffineU.fil F.lm L p

def chartInto (L p : ℕ) :
    Cx.NatX (F.chartFil L p) (F.trayFil L p).Rsections :=
  AffineU.intoFil _ _ _

abbrev genericTray (L : ℕ) :=
  famU (algebraMap ℤ ℚ) F.generic (le_refl (L : ℕ∞))

def openLog (p : ℕ) : Cx.NatX (F.logF p) (DR F.lu) :=
  F.forgetMap.dr.comp (drInc _ _)

def openChart (L p : ℕ) :
    Cx.NatX (F.chartFil L p) (AffineU.complex F.lu L) :=
  (AffineU.pull L _ F.forgetMap).comp <|
    (AffineU.pull L _ F.generic).comp (AffineU.inc _ _ _)

namespace Room

variable {F} (h : F.Room L) (p : ℕ)

def evalTray : Cx.NatX (F.tray L).cdga.cx.Rsections (DR F.lb) :=
  (AffineU.forms _ h.atB).rg.comp (F.genericTray L).cdga.cx.rg

def evalTrayFil : Cx.NatX (F.trayFil L p).Rsections (F.logF p) :=
  (AffineU.formsFil _ h.atB p).rg.comp ((F.genericTray L).fil p).rg

def eval : Cx.NatX (F.chartFil L p) (F.logF p) :=
  (AffineU.evalFil _ h.atB p).comp (AffineU.pullFil _ _ F.generic p)

def evalOpen : Cx.NatX (F.chartFil L p) F.openSec :=
  (AffineU.evalSec _ h.atU).comp (F.openChart L p)

section
open Cx
variable {A B C D E G H H' : Iᵒᵖ ⥤ Cx.{0}}

private lemma tile {x : NatX A B} {y : NatX B C} {z : NatX C D}
    {u : NatX A E} {v : NatX E C} {w : NatX E D}
    (e : y.comp x = v.comp u) (f : w = z.comp v) :
    (z.comp y).comp x = w.comp u := by rw [f, NatX.comp_assoc, e, NatX.comp_assoc]

private lemma tile3 {i : NatX A B} {x : NatX B C} {y : NatX C D}
    {s : NatX D E} {t : NatX E G} {v : NatX D G}
    {w : NatX C H} {z : NatX H G} {j : NatX H' C} {f : NatX A H'}
    {P : Iᵒᵖ ⥤ Cx.{0}} {k : NatX P H} {g : NatX H' P}
    (a : v = t.comp s)
    (b : z.comp w = v.comp y)
    (c : x.comp i = j.comp f)
    (d : w.comp j = k.comp g) :
    t.comp (s.comp (y.comp (x.comp i))) = (z.comp k).comp (g.comp f) := by
  rw [← NatX.comp_assoc, ← a, ← NatX.comp_assoc, ← b, c]
  simp only [NatX.comp_assoc]
  rw [← NatX.comp_assoc w, d, NatX.comp_assoc]

end

lemma eval_into :
    (h.evalTrayFil p).comp (F.chartInto L p) = h.eval p :=
  tile (AffineU.intoFil_nat L _ F.generic p) (AffineU.evalFil_into _ h.atB p)

lemma eval_open :
    (coeffs F.lu).intoRsections.comp (h.evalOpen p) =
      (F.openLog p).comp (h.eval p) :=
  tile3 (AffineU.eval_sec _ h.atU) (AffineU.eval_nat _ h.atB _ h.atU _ F.forgetMap)
    (AffineU.pull_inc L _ F.generic p) (AffineU.eval_inc _ h.atB p)

private lemma sub2 {R S T : Sites I} {A : Coeffs R} {B : Coeffs S} {C : Coeffs T}
    (a : A.Arrow B) (b : B.Arrow C)
    {X : A.Subcomplex} {Y : B.Subcomplex} {Z : C.Subcomplex}
    (u : a.MapsTo X Y) (v : b.MapsTo Y Z) :
    (b.rg.comp a.rg).comp X.ι.rg =
      Z.ι.rg.comp ((b.restrict v).rg.comp (a.restrict u).rg) := by
  rw [← Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_arrow]
  simp only [← Coeffs.Arrow.rg_comp]
  exact congrArg Coeffs.Arrow.rg
    (Coeffs.Arrow.chain2 (a.ι_restrict u) (b.ι_restrict v)).symm

lemma evalTrayFil_inc :
    h.evalTray.comp ((F.tray L).fil p).ι.rg =
      (drInc F.lb p).comp (h.evalTrayFil p) :=
  sub2 (F.genericTray L).cdga.cx (AffineU.forms _ h.atB)
    ((F.genericTray L).mapsTo_fil p) (AffineU.forms_mapsTo _ h.atB p)

end Room

variable {F} {J : Type} [SmallCategory J] (t : J ⥤ I)

lemma Room.pre (h : F.Room L) : (F.pre t).Room L :=
  ⟨h.1, fun _ => h.2.1 _, fun _ => h.2.2 _⟩

lemma logF_pre (p : ℕ) :
    t.op ⋙ F.logF p = (F.pre t).logF p := rfl

lemma trayFil_pre (L p : ℕ) :
    t.op ⋙ (F.trayFil L p).Rsections = ((F.pre t).trayFil L p).Rsections := rfl

private lemma openLog_app_pre (p : ℕ) (i : Jᵒᵖ) :
    (F.openLog p).app (t.op.obj i) = ((F.pre t).openLog p).app i := rfl

private lemma evalTrayFil_app_pre (h : F.Room L) (p : ℕ) (i : Jᵒᵖ) :
    (h.evalTrayFil p).app (t.op.obj i) = ((h.pre t).evalTrayFil p).app i := rfl

lemma openLog_pre (p : ℕ) :
    (F.openLog p).whisker t.op = (F.pre t).openLog p :=
  Cx.NatX.ext (openLog_app_pre (F := F) t p)

lemma evalTrayFil_pre (h : F.Room L) (p : ℕ) :
    (h.evalTrayFil p).whisker t.op = (h.pre t).evalTrayFil p :=
  Cx.NatX.ext (evalTrayFil_app_pre t h p)

end Frame
end OAI.NumberTheory.Transcendence.IntegralSearch
