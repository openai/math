module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.LogGamma
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
public import OAI.NumberTheory.Transcendence.Deep.TraySh.AffineU
public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Words

/-! # Reading an affine U cochain as a global form -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective Deep Deep.Period LogFam

variable {I : Type} [SmallCategory I] {k : Type} [CommRing k]

variable {L : ℕ∞}

private lemma point {B P Q : PLRing.{0,0}} {c : B.Hom P} {c' : B.Hom Q}
    {D : Diff Q.log} {φ : B.Hom B}
    {d : PDBase B} (hf : d.π = 0)
    (hc : d.Valid c) (hc' : d.Valid c')
    (h : D.AllowsBase c') (ha : (h.tray d).At L)
    (m : d.Map d φ) (p : P.Hom Q) (sq : p.comp c = c'.comp φ)
    {x} {l} (r : EffectiveU.Reads (hc.residue L) x l) :
    (h.fineFull d hf ha).f ((hc.map hc' le_rfl m p sq).f x) =
      l.eval (fun a => D.of (p.ring a)) (fun a => D.Dx (p.ring a)) := by
  have e :
      ((h.fineFull d hf ha).comp (hc.map hc' le_rfl m p sq)).res.comp (hc.residue L) =
        (h.drop d).comp p := by
    rw [Tray.Hom.comp_res, PLRing.Hom.comp_assoc, PDBase.Valid.map_residue,
      ← PLRing.Hom.comp_assoc, h.fineFull_residue]
  simp only [← D.d_of]
  exact r _ ((h.fineFull d hf ha).comp (hc.map hc' le_rfl m p sq))
    (h.fine_J d hf) (fun a => D.base (p.ring a))
    (fun a => PLRing.Hom.congr_ring e a)

namespace Evaluate

open AffineU

section
variable (F : I ⥤ Families k) (i : I)

@[implicit_reducible]
def global := (F.obj i).total.glob

@[implicit_reducible]
def base : (Prelog.units k).bundle.Hom (global F i) :=
  ((chart F).app i).sections

lemma base_eq (x : k) :
    (base F i).ring x = (F.obj i).total.gamma (Sp.adj (F.obj i).π.hom x) := by
  refine (F.obj i).total.glob_ext (fun y => ?_)
  change ((chart F).app i).ring x y = _
  rw [LogSch.evGlob_gamma, ← Scheme.Hom.spCoord_toSpecΓ,
    ← Scheme.Hom.spCoord_comp_map, ← PLRingSh.Chart.spCoord_geom, chart_geom]
  exact congrArg (fun f => Scheme.Hom.spCoord f x y) (Sp.adj.left_inv _).symm

abbrev isValid : (PDBase.basic k).Valid (base F i) := valid F i

end

@[implicit_reducible]
def carrier (F : I ⥤ Families k) (L : ℕ∞) (i : I) : Tray :=
  (isValid F i).univ L

variable {F : I ⥤ Families k} (h : Permits F) (ha : h.baseTray.At L) (i : I)
    {n : ℤ}

private lemma point_eval (x : (carrier F L i).cx.E n) {l}
    (r : EffectiveU.Reads ((isValid F i).residue L) x.val l)
    (y : (F.obj i).X) :
    ((((coeffs F).obj i).globalEval y).f n (((evalSec h ha).app (.op i)).f n x)).val =
      l.eval
        (fun a => ((F.obj i).diff.stalk y).of ((F.obj i).total.evGlob y a))
        (fun a => ((F.obj i).diff.stalk y).Dx ((F.obj i).total.evGlob y a)) := by
  have e := congrArg (fun w => Cx.Hom.f w n x) (evalSec_eval h ha i y)
  refine Eq.trans (congrArg GA.Piece.val e) ?_
  exact point rfl (isValid F i) ((chart F).valid_basic i y) (h i y) (ha i y)
    (PDBase.basic_map (.id _)) ((F.obj i).total.chartGlob.stalk y) rfl r

abbrev opens (X : I ⥤ SchFT k) := X ⋙ ofSFT _

variable (X : I ⥤ SchFT k) (g : Permits (opens X)) (ga : g.baseTray.At L)

/-- Evaluation into ordinary forms. -/
def output :
    (carrier (opens X) L i).cx ⟶ₖ NForms.cx (X.obj i) :=
  (evalSec g ga).app (.op i)

lemma output_eq (x : (carrier (opens X) L i).cx.E n) {l}
    (r : EffectiveU.Reads ((isValid (opens X) i).residue L) x.val l)
    (deg : l.Deg n) :
    (output i X g ga).f n x =
      NForms.mk (X.obj i)
        (l.subst ((opens X).obj i).total.gamma.symm)
        (deg.subst _) := by
  refine ((NForms.mk_eq_iff ..).mpr (funext fun y => ?_)).symm
  rw [NForms.eval, DWords.eval_subst]
  have e (a) : (X.obj i).X.germOs ⊤ y trivial (((opens X).obj i).total.gamma.symm a) =
      ((opens X).obj i).total.evGlob y a :=
    ((opens X).obj i).total.germ_gamma y a
  simp only [e]
  exact (point_eval g ga i x r y).symm

variable (F)

variable {k' : Type} [CommRing k'] (G : I ⥤ Families k')

def move (L : ℕ∞) {j : I} (f : i ⟶ j) :
    (carrier F L j).Hom (carrier F L i) :=
  (isValid F j).map (isValid F i) le_rfl (PDBase.basic_map (.id _))
    (F.map f).hom.globMap (move_sq F f)

def pull (L : ℕ∞) (u : k →+* k') (m : DMap G F (LogSch.unitsMap (Sp.map u))) :
    (carrier F L i).Hom (carrier G L i) :=
  (isValid F i).map (isValid G i) le_rfl (PDBase.basic_map u)
    (m.app i).hom.globMap (pullTray_sq u m i)

end Evaluate
end OAI.NumberTheory.Transcendence.IntegralSearch
