module

public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.AG.GD.Approximate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-!
# Stages for charge calibration

An adornment over plain residual raw data is polarized. After base
change along *any* increase of raw level, it admits a smooth model
and has the approximation property needed for calibration. For
example, certain components of explicit blowups.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
variable {l m n : ℕ} {O P : Layer S}

/-- Stage over plain raw data (residual). -/
abbrev Lug (S : Shape R) (l : ℕ) := Stage (S.atlasAct l)

namespace Layer

def project (O : Layer S) (h : l ≤ O.level) : O.sp ⟶ S.atlas l :=
  O.spBase ≫ S.forget (by exact_mod_cast h)

lemma equivariant_project (O : Layer S) (h : l ≤ O.level) :
    O.spAct.Equivariant (S.atlasAct l) (O.project h) :=
  O.equivariant_spBase.trans (S.equivariant_forget _)

lemma project_after (h : l ≤ m) (k : m ≤ O.level) :
    O.project k ≫ S.forget (by exact_mod_cast h) = O.project (h.trans k) := by
  ext; exact S.forget_forget ..

lemma Map.forget_sp (f : O.Map P) :
    f.sp ≫ P.spBase = O.project (by exact_mod_cast f.le) := by
  ext; exact f.base _

@[reassoc] lemma Map.project_sp (f : O.Map P) (h : l ≤ P.level) :
    f.sp ≫ P.project h = O.project (h.trans (by exact_mod_cast f.le)) := by
  rw [← project_after (O := O) h (by exact_mod_cast f.le), ← f.forget_sp]
  rfl

end Layer

namespace Lug

variable (Z : Lug S l)

def rise (h : l ≤ m) : Lug S m :=
  Z.pull (S.equivariant_forget (by exact_mod_cast h))

def riseMap (h : l ≤ m) : (Z.rise h).space ⟶ Z.space :=
  Z.pullMap _

lemma rise_pullback (h : l ≤ m) :
    IsPullback (Z.riseMap h) (Z.rise h).map Z.map (S.forget (by exact_mod_cast h)) :=
  pb.isPullback ..

lemma rise_equivariant (h : l ≤ m) :
    (Z.rise h).act.Equivariant Z.act (Z.riseMap h) := Z.pull_equivariant _

structure Adornment : Prop where
  proper : PQPProper Z.map
  ample : ∃ L : ELine Z.gd, RelAmple Z.map L.val
  approx {m : ℕ} (h : l ≤ m) : GD.Approximable R.p (Z.rise h).gd
  smooth {m : ℕ} (h : l ≤ m) : ∃ d, SmoothModel R.p (Z.rise h).space d


def «on» (O : Layer S) (h : l ≤ O.level) : Special O :=
  Z.pull (O.equivariant_project h)

def onMap (h : l ≤ O.level) : (Z.on O h).space ⟶ Z.space :=
  Z.pullMap _

lemma on_pullback (h : l ≤ O.level) :
    IsPullback (Z.onMap h) (Z.on O h).map Z.map (O.project h) := pb.isPullback ..

lemma on_equivariant (h : l ≤ O.level) :
    (Z.on O h).act.Equivariant Z.act (Z.onMap h) := Z.pull_equivariant _


end Lug

namespace Reframe.Equivariant

open Langlands
open Shape

variable {V X Y Z B : Space R.k} {v x y z : ℕ∞}
  {t : V ⟶ S.inputs} {u : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {s : Z ⟶ S.inputs}
  {A : Reframe v t} {H : Reframe x u} {C : Reframe y r} {D : Reframe z s}
  {q : V ⟶ X} {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ B} {j : Z ⟶ B}

lemma of_two (sq : IsPullback f g i j) (hf : H.Equivariant C f)
    (hg : H.Equivariant D g) (h₁ : A.Equivariant C (q ≫ f)) (h₂ : A.Equivariant D (q ≫ g))
    (le : x ≤ v) : A.Equivariant H q where
  le := le
  inputs a := (hf.inputs _).symm.trans (h₁.inputs a)
  action _ _ _ := sq.app_ext
    ((h₁.action ..).trans ((C.act_congr (Actor.lower_lower ..).symm rfl).trans
      (hf.action ..).symm))
    ((h₂.action ..).trans ((D.act_congr (Actor.lower_lower ..).symm rfl).trans
      (hg.action ..).symm))

end Reframe.Equivariant

namespace Lug

variable (Z : Lug S l) {A : Space R.k} {a : A ⟶ S.inputs} {n : ℕ∞} {P' : Reframe n a}


lemma equivariant_on (h : l ≤ O.level) {f : A ⟶ (Z.on O h).space}
    (hoff : P'.Equivariant Z.act (f ≫ Z.onMap h))
    (hlayer : P'.Equivariant O.spAct (f ≫ (Z.on O h).map)) :
    P'.Equivariant (Z.on O h).act f :=
  .of_two (Z.on_pullback h) (Z.on_equivariant h) (Z.on O h).equivariant hoff hlayer hlayer.le

/-- Move along a map of layers. -/
def shift (f : O.Map P) (h : l ≤ O.level) (h' : l ≤ P.level) :
    Special.Map f (Z.on O h) (Z.on P h') where
  map := pb.lift (Z.onMap h) ((Z.on O h).map ≫ f.sp) (by
    rw [Category.assoc,f.project_sp]; exact (Z.on_pullback h).w)
  over := rfl
  equivariant := Z.equivariant_on h' (Z.on_equivariant h)
    ((Z.on O h).equivariant.trans f.sp_equivariant)

@[reassoc (attr := simp)] lemma shift_onMap (f : O.Map P) (h : l ≤ O.level)
    (h' : l ≤ P.level) : (Z.shift f h h').map ≫ Z.onMap h' = Z.onMap h := rfl

lemma shift_pullback (f : O.Map P) (h : l ≤ O.level) (h' : l ≤ P.level) :
    IsPullback (Z.shift f h h').map (Z.on O h).map (Z.on P h').map f.sp := by
  apply IsPullback.of_right _ (Z.shift f h h').over (Z.on_pullback h')
  rw [shift_onMap,f.project_sp]
  exact Z.on_pullback h


/-- At a layer, the space also lies over the stage at that raw level. -/
def rim (h : l ≤ O.level) : (Z.on O h).space ⟶ (Z.rise h).space :=
  pb.lift (Z.onMap h) ((Z.on O h).map ≫ O.spBase) (Z.on_pullback h).w

@[reassoc (attr := simp)] lemma rim_riseMap (h : l ≤ O.level) :
    Z.rim h ≫ Z.riseMap h = Z.onMap h := rfl

lemma rim_equivariant (h : l ≤ O.level) :
    (Z.on O h).act.Equivariant (Z.rise h).act (Z.rim h) :=
  .of_two (Z.rise_pullback h) (Z.rise_equivariant h) (Z.rise h).equivariant
    (Z.on_equivariant h) ((Z.on O h).equivariant.trans O.equivariant_spBase) le_rfl

lemma rim_pullback (h : l ≤ O.level) :
    IsPullback (Z.rim h) (Z.on O h).map (Z.rise h).map O.spBase :=
  .of_right (Z.on_pullback h) rfl (Z.rise_pullback h)


end Lug
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ}

/-- Two adorned wings of a model, with a stamp cutting out the Q wing. -/
structure Drape (M : Model (Layer.plain W l) T) where
  e : EStamp M.gd
  S : Lug W l
  Q : Lug W l
  adornS : S.Adornment
  adornQ : Q.Adornment
  s : S.space ⟶ M.special.space
  q : Q.space ⟶ M.special.space
  s_equivariant : S.act.Equivariant M.special.act s
  q_equivariant : Q.act.Equivariant M.special.act q
  s_base : s ≫ M.special.base = S.map
  q_base : q ≫ M.special.base = Q.map
  s_closed : ClosedImm s
  q_closed : ClosedImm q
  cover : Set.range (ptMap s) ∪ Set.range (ptMap q) = Set.univ
  range : Set.range (ptMap q) = (e.pull M.gdSp).supp
  strict : Dense (((e.pull M.gdSp).pull s_equivariant.map).suppᶜ)
  vertical : ∀ ⦃A⦄ (x : M.space A), IsUnit (M.param.val x) → e.ideal.val x = ⊤

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

