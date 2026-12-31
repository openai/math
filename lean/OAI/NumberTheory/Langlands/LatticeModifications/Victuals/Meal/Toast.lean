module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Soiree

/-!
# Put the yacht in the forge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

section
open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}

variable [LiftAPI R.toGround] [PrincipalizeLaw S] [SeasonAPI S]

lemma etch_mark {X : Model O T} (f : Y.Hoist X) (h : Y.Season d) (pos : 0 < u)
    {B I : Type*} [LinearOrder I] {m : Loom X.farm B I} {l r a}
    (work : m.Works l r a) (v i) :
    (till Y u).Etch (lift Y u (EPicR.pull f.special.gdMap (l.horiz v)))
      (fun z => Link.marks m.toBean u (drops f z) v i)
      {z | m.toBean.Guard (drops f z) v i} := by
  unfold Link.marks
  simp only [work.eval]
  refine (etch_reed f h pos (work.etched v i)).swap (.of_forall fun (k : Station Y) => ?_)
  exact (congrArg (fun g => EPicR.pull g (l.horiz v))
      (k.down.special.gd_trans f.special)).trans
    (epTrans k.down.special.gdMap f.special.gdMap (l.horiz v))

end

open _root_.CategoryTheory AG Space Wall
open Link
variable {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}
    (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    {J C I : Type} (D : Dialect J C S.Panel I)

local notation "Y" => w.yachtModel O h
local notation "X" => w.sailModel O h
open Insertion Crewed

lemma painted (p : S.Panel → ℝ) (v) :
    D.j • (f.unitSlope • EPicR.pull (Y).gdSp (paint w h v).cl) +
    EPicR.pull (w.hoist O h).special.gdMap
      (w.billS O h p (D.slope f.speed v)) = D.gross w h p := by
  rw [smul_smul, add_comm]
  cases v with
  | none => exact (w.billY_U ..).symm
  | some i =>
    refine (w.billY_V O h p (D.slope f.speed none) (D.slope f.speed (some i)) D.j i ?_ ?_).symm
    · rw [D.toSimplex.slope_none, Simplex.slope, ite_eq_left rfl, mul_add, mul_one, add_div]
    · intro j hj
      rw [D.toSimplex.slope_none, Simplex.slope,
        ite_eq_right (mt Option.some.inj hj.symm), add_zero]

def peal (m : Bean (Walk X) (Option S.Panel) I) (u : ℝ) (z : Walk Y) :
    Chime S.Panel I where
  bell v := bell w h D u v z
  x := marks m u (drops (w.hoist O h) z)

lemma peal_regular {m : Bean (Walk X) (Option S.Panel) I} {u : ℝ}
    (pos : 0 < u) (dep : 0 < D.D) (z) :
    (peal w h D m u z).Regular :=
  ⟨bell_nn w h D pos dep z, bell_unit w h D pos dep z⟩

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    [LinearOrder I] [Fintype I]
variable [StampAPI] [LiftAPI R.toGround] [PrincipalizeLaw S] [SeasonAPI S]

lemma toasted (yacht : (Y).Season S.dim) {m : Loom (X).farm (Option S.Panel) I}
    {l r a} (work : m.Works l r a)
    {p : S.Panel → ℝ}
    (eqn : ∀ v, l.horiz v = w.billS O h p (D.slope f.speed v))
    {P u} (clean : D.Clean m.toBean P u) :
    (showpiece D (peal w h D m.toBean u)).Good (till Y u)
      (fun _ => D.σ • lift Y u (D.gross w h p)) D.τ := by
  have pos := clean.trial.money
  have dep := show 0 < D.D from lt_of_lt_of_le (by norm_num) clean.depth
  let B v := lift Y u (f.unitSlope • EPicR.pull (Y).gdSp (paint w h v).cl)
  let hrz v := w.billS O h p (D.slope f.speed v)
  let L v := lift Y u (EPicR.pull (w.hoist O h).special.gdMap (hrz v))
  refine decorous (f := drops (w.hoist O h)) (B := B) (L := L)
    (good yacht pos clean.rat) clean work.toLaw (peal_regular w h D pos dep)
    (fun _ => rfl) ?_ ?_ ?_
  · intro v
    unfold B L hrz
    rw [← map_smul, ← map_add, painted]
  · intro v
    have cw : Till.Cash f.unitSlope := (Till.Cash.nat f.W).div (.nat _)
    have c2 : Till.Cash (2 : ℝ) := ⟨2, by norm_num⟩
    exact etch_chank yacht (paint w h v) pos f.unitSlope_pos
      (show 0 < 2 * D.D from by positivity) clean.rat cw (c2.mul clean.cash.D)
  · intro v i
    have g := etch_mark (w.hoist O h) yacht pos work v i
    rw [eqn] at g
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
