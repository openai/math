module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket
public import OAI.NumberTheory.Langlands.Peat

/-!
Column portrait matches the jacket low and high cuts on a valid
letter. Further signed cuts are raised from the gear object by
exactly the same cospan.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Dust Supply

theorem Costumer.ambient_deg [JacketKit] {K : Ac.{0}} [Tensor K] {E : Costumer K}
    (e : E.On) {T : Tray} (n : T.Names) {Y} (y : Y ⊆ T.kit.tokens) :
    (E.ambient T).v (deg Y) = ((E.mill T).cell (T.cell Y)).col :=
  (Book.grade_spec (JacketKit.cols n (e.mill n).valid)).2.obj y

namespace Costume.Jacket
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {a : S.Record} {T : Tray} (j : x.Jacket a T)
variable (v : x.View)

def drape (g) (p : Sb ((x.eye v).eval ((x.gear a).v g))) :=
  ((x.eye v).eval.map (j.π.app g)).pull (((x.eye v).eval.map (j.i.app g)).push p)

lemma drape_bot (g) :
    j.drape v g ⊥ = ((x.eye v).eval.map (j.π.app g)).ker := by simp [drape]

lemma drape_top (g) :
    j.drape v g ⊤ = ((x.eye v).eval.map (j.π.app g)).pull
      ((x.eye v).eval.map (j.i.app g)).range := by simp [drape]

def lining (hi : Bool) (g) := j.drape v g (if hi then ⊤ else ⊥)

end Costume.Jacket

private lemma square_heq {C : Ac} [Abel C]
    {X X' Y Y' Z Z' : C} {f : Mor X Y} {f' : Mor X' Y'}
    {g : Mor Z Y} {g' : Mor Z' Y'}
    (a : ArrowEq f f') (b : ArrowEq g g') :
    HEq f.ker f'.ker ∧ HEq (f.pull g.range) (f'.pull g'.range) := by
  cases a
  cases b
  exact ⟨HEq.rfl, HEq.rfl⟩

namespace Place.Issuer

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop) (r : (t.script S).Record)
variable (w : {x : ℝ // 0 < x}) {T : Tray}

set_option backward.isDefEq.respectTransparency.types false in
lemma lining (e : r.tray = T) (j : (t.costume s).Jacket r T)
    {Y} (y : Y ⊆ T.kit.tokens) :
    HEq (j.lining w false (deg Y)) ((t.photograph s r w e).col (T.cell Y)) ∧
    HEq (j.lining w true (deg Y)) (t.peat s r w (T.cell Y) e) := by
  simp only [Costume.Jacket.lining, Bool.false_eq_true, ↓reduceIte,
    Costume.Jacket.drape_bot, Costume.Jacket.drape_top]
  subst T
  exact square_heq
    ((j.π_deg y).map (d.armor.eye w).eval)
    ((j.i_deg y).map (d.armor.eye w).eval)

end Place.Issuer
end OAI.NumberTheory.Langlands.LatticeModifications
