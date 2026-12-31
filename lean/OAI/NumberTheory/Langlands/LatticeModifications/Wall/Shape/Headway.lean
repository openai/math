module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Hull

import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Comparing pair readings on increasing the three levels

No uniqueness assumptions on the choice of Wake.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} {S : Shape R}

lemma path_run {m m' l n : ℕ∞} (k : S.Fits m l) (k' : S.Fits m' n)
    (hm : m ≤ m') (hl : l ≤ n) {F} {x : S.atlas l F} {y : S.atlas n F}
    (e : (S.run k).app x = (S.run k).app ((S.forget hl).app y))
    (i) {w} (hw : (S.profile i).word = w) :
    (S.voyage k i hw ≫ returnLeg.path ..).app x =
      (S.voyage k' i hw ≫ returnLeg.path ..).app y := by
  subst w
  have sq : S.run k' ≫ S.descendTrim hm = S.forget hl ≫ S.run k :=
    congrArg (· ≫ S.seat m) (cross_bridge k k' hm hl)
  rw [← comp_app,← sq] at e
  exact congrArg (S.locate m i).app e

namespace Rattle

variable {r : S.Rattle} {A : Ordnance S}
  {M : Model (Layer.plain S 1) A.T}
  {B B' : Ordnance r.dst} {l q n q' m m' : ℕ}
  {k : S.Fits m l} {k' : S.Fits m' n} {s : r.dst.Fits m q} {s' : r.dst.Fits m' q'}

namespace Roll.Wake

variable {p : r.Roll A M B l q} {e : r.Hot → EStamp M.gd}
  (w : p.Wake e k s) (z : r.Hot)

/-- Gear with full chain but no output basis. -/
abbrev vessel := (w.play z).map ≫ uGear.body ..

lemma vessel_fst {F} (x) :
    (w.vessel z ≫ gear.fst ..).app x =
      (z.old k ≫ returnLeg.path ..).app (p.sprit.app (A := F) x) := by
  have u := (w.play z).fst
  change (w.play z).map ≫ _ = p.sprit ≫ _ at u
  rw [vessel,Category.assoc,← uGear.fst_path,← Category.assoc,u]; rfl

lemma vessel_snd {F} (x : p.port F) :
    (w.vessel z ≫ gear.snd ..).app (p.gate.app x) =
      (z.new s ≫ returnLeg.path ..).app (p.look.app x) := by
  have u := (w.play z).snd
  exact congrArg (returnLeg.path ..).app (congrArg (·.app x) u)

end Roll.Wake

private lemma zar_two {U V X X' Z : Space R.k} [ZariskiSep Z]
    {u : U ⟶ X} {v : V ⟶ X'} (su : ZarSurj u) (sv : ZarSurj v)
    {d : X' ⟶ X} {g : X ⟶ Z} {g' : X' ⟶ Z}
    (h : ∀ {F} (x : U F) (y : V F), u.app x = d.app (v.app y) →
      g.app (u.app x) = g'.app (v.app y)) :
    d ≫ g = g' := by
  apply sv.hom_ext
  ext A y
  refine LocEq.eq ((su (d.app (v.app y))).mono ?_)
  rintro F f ⟨x,e⟩
  rw [← Hom.naturality,← Hom.naturality]
  rw [← d.naturality,← v.naturality] at e
  simpa only [comp_app,e] using h x _ e

namespace Beacon

variable {o : r.Spark A} [ChartedAPI R.k] (b : Beacon o)
  {ab : r.Match A B} {pos : 1 ≤ q} {ok : q+3 ≤ l}
  {ab' : r.Match A B'} {pos' : 1 ≤ q'} {ok' : q'+3 ≤ n}
  {e e' : r.Hot → EStamp b.M.gd}
  (w : (b.roll ab pos ok).Wake e k s) (w' : (b.roll ab' pos' ok').Wake e' k' s')
  (i : l ≤ n) (j : q ≤ q') (h : m ≤ m')

local notation "rope" => b.M.hawse (Roll.one_le (b.roll ab pos ok)) i

include j h

lemma same_vessel (z : r.Hot) : rope ≫ w.vessel z = w'.vessel z := by
  replace h := ENat.natCast_le_natCast.mpr h
  replace j := ENat.natCast_le_natCast.mpr j
  apply gear.ext
  · rw [Category.assoc]
    apply Space.hom_ext
    intro F x
    rw [comp_app,w.vessel_fst,w'.vessel_fst]
    exact path_run k k' h (ENat.natCast_le_natCast.mpr i) (congrArg _ (congrArg (·.app x)
      (b.M.hawse_square (b.roll ab pos ok).one_le i).w)) ..
  · rw [Category.assoc]
    apply zar_two (b.roll ab pos ok).arch.gate_surj (b.roll ab' pos' ok').arch.gate_surj
    intro F x y hxy
    rw [w.vessel_snd,w'.vessel_snd]
    exact path_run s s' h j (b.same_look ab pos ok ab' pos' ok' s i j x y hxy) ..

lemma same_course : rope ≫ w.course = w'.course :=
  pi.hom_ext (fun z => congrArg (· ≫ gear.core ..) (b.same_vessel w w' i j h z))

end Beacon
end Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
