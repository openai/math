module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtWatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Hoist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke

/-!
# Set sail

The fixed payload over a layer gives two models (sail and yacht);
we have specified equivariant lines on them as well as invariant
coordinates on the yacht model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

lemma Model.yacht_one_sp {O : Layer S} (M : Model O 0) (h : (1:ℕ∞) ≤ O.level) :
    M.spIncl ≫ M.map ≫ O.base ≫ S.forget h = M.special.low h := by
  rw [← Category.assoc, show M.spIncl ≫ M.map = _ from pb.condition ..]
  rfl

lemma Model.yacht_one_sp_arr {O : Layer S} (M : Model O 0) (h : (1:ℕ∞) ≤ O.level) :
    M.gdSp.arr ≫ (M.yacht_one h).map.arr = (M.special.lowMap h).arr :=
  (congrArg GD.Map.arr (M.equivariant_spIncl.gd_trans (M.yacht_one h))).symm.trans
    (Reframe.Equivariant.gd_congr _ _ (M.yacht_one_sp h))

namespace Fan.Wrap

variable {f : Fan S} (w : f.Wrap) (O : Layer S) (h : (1:ℕ∞) ≤ O.level)

def sailModel : Model O 0 :=
  Reframe.deck (O.yacht_one h) w.wind

def yachtModel : Model O 0 :=
  Reframe.deck (O.yacht_one h) w.hull

def sailView : (w.sailModel O h).space ⟶ S.sailSpace :=
  Reframe.deckView _ _

def yachtView : (w.yachtModel O h).space ⟶ f.yacht :=
  Reframe.deckView _ _

def hoist : (w.yachtModel O h).Hoist (w.sailModel O h) :=
  ⟨Reframe.deckMap _ _ _ f.toSail, rfl, Reframe.equivariant_deckMap _ w.equiv⟩

lemma watches_sail :
    Reframe.Watches ((w.sailModel O h).yacht_one h) w.wind (w.sailView O h) :=
  Reframe.watches_deck _ _

lemma watches_yacht :
    Reframe.Watches ((w.yachtModel O h).yacht_one h) w.hull (w.yachtView O h) :=
  Reframe.watches_deck _ _

def plumeHull (j : S.Panel) : ELine w.hull.gd :=
  (w.plume j).line.pull w.equiv.map

def ropeHull (j : S.Panel) : ELine w.hull.gd :=
  ((w.plumeHull j).dual.pow (f.w.mult j)).mul w.cloth.line

def plumeS (j : S.Panel) : ELine (w.sailModel O h).gd :=
  (w.plume j).line.pull (w.watches_sail O h).map

def plumeY (j : S.Panel) : ELine (w.yachtModel O h).gd :=
  (w.plumeHull j).pull (w.watches_yacht O h).map

def clothY : ELine (w.yachtModel O h).gd :=
  w.cloth.line.pull (w.watches_yacht O h).map

private lemma pull_eq {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {a b : X ⟶ Y} {f : GD.Map G H a} {g : GD.Map G H b}
    (e : a = b) (d : f.arr = g.arr) (L : ELine H) : L.pull f = L.pull g := by
  cases e; cases f; cases g; cases d; rfl

private lemma pull_square {k : Type} [CommRing k] {X Y Z W : Space k}
    {G : GD X} {H : GD Y} {I : GD Z} {J : GD W}
    {p : X ⟶ Y} {q : X ⟶ Z} {r : Y ⟶ W} {s : Z ⟶ W}
    (a : GD.Map G H p) (b : GD.Map G I q) (c : GD.Map H J r) (d : GD.Map I J s)
    (e : p ≫ r = q ≫ s) (h : a.arr ≫ c.arr = b.arr ≫ d.arr) (L : ELine J) :
    (L.pull c).pull a = (L.pull d).pull b :=
  pull_eq (f := a.trans c) (g := b.trans d) e h L

lemma plumeY_eq_pull (j) :
    w.plumeY O h j = (w.plumeS O h j).pull (w.hoist O h).gd :=
  pull_square (w.watches_yacht O h).map (w.hoist O h).gd w.equiv.map (w.watches_sail O h).map
    rfl (Reframe.deck_square _ w.equiv) (w.plume j).line

def U₀ : Cup.Stroke w.hull.gd :=
  ⟨w.cloth.line, _, w.Uinv⟩

def V₀ (j : S.Panel) : Cup.Stroke w.hull.gd :=
  ⟨w.ropeHull j, _, w.Vinv j⟩

def U : Cup.Stroke (w.yachtModel O h).gd :=
  w.U₀.pull (w.watches_yacht O h).map

def V (j : S.Panel) : Cup.Stroke (w.yachtModel O h).gd :=
  (w.V₀ j).pull (w.watches_yacht O h).map

lemma U_L : (w.U O h).L = w.clothY O h := rfl

lemma V_L (j) : (w.V O h j).L =
    ((w.plumeY O h j).dual.pow (f.w.mult j)).mul (w.clothY O h) := by
  show (w.ropeHull j).pull _ = _
  rw [ropeHull, ELine.pull_mul, ELine.pull_pow, ELine.pull_dual]
  rfl

/-- Handy predicate for forgetting equivariance. -/
def Reads {k : Type} [CommRing k] {X Y : Space k} {G : GD X}
    (s : Cup.Stroke G) (v : X ⟶ Y) (M : QC.Line Y) (t : M.sheaf.Sec) : Prop :=
  (⟨s.L.val, s.s⟩ : Σ L : QC.Line X, L.sheaf.Sec) = ⟨M.pull v, t.pull v⟩

lemma U_reads : Reads (w.U O h) (w.yachtView O h) f.yachtLine f.yachtU := rfl

lemma V_reads (j) : Reads (w.V O h j) (w.yachtView O h) (f.yachtEdge j) (w.jib.V j) := rfl

open EPicR

def ellS (i : S.Panel) : EPicR (w.sailModel O h).special.gd :=
  -pull (w.sailModel O h).gdSp (cls (w.plumeS O h i))

def ellY (i : S.Panel) : EPicR (w.yachtModel O h).special.gd :=
  -pull (w.yachtModel O h).gdSp (cls (w.plumeY O h i))

def xiY : EPicR (w.yachtModel O h).special.gd :=
  f.unitSlope • pull (w.yachtModel O h).gdSp (cls (w.clothY O h))

def billY (p g : S.Panel → ℝ) (j : ℝ) : EPicR (w.yachtModel O h).special.gd :=
  (w.yachtModel O h).special.hrz p - (∑ i, g i • w.ellY O h i) + j • w.xiY O h

lemma ellY_eq (i) :
    w.ellY O h i = pull (w.hoist O h).special.gdMap (w.ellS O h i) := by
  let a := (w.hoist O h).farmMap
  rw [ellY, plumeY_eq_pull, ← pull_cls, ← pull_comp, ellS, map_neg, ← pull_comp]
  exact congrArg Neg.neg (DFunLike.congr_fun (pull_eq_of_arr a.comm.symm a.comm_arr.symm) _)

lemma unit_bill :
    f.unitSlope • pull (w.yachtModel O h).gdSp (w.U O h).cl = w.xiY O h := rfl

lemma edge_bill (i) :
    pull (w.yachtModel O h).gdSp (w.V O h i).cl =
      (f.w.mult i) • w.ellY O h i + pull (w.yachtModel O h).gdSp (w.U O h).cl := by
  rw [Cup.Stroke.cl, V_L, ELine.cls_mul, ELine.cls_pow, ELine.cls_dual,
    natCast_zsmul, map_add, map_nsmul, map_neg, map_add, map_nsmul, map_neg]
  rfl

/-- Relative bill on the level-one yacht. -/
def hullBill (p g : S.Panel → ℝ) (j : ℝ) : EPicR w.hull.gd :=
  pull w.hull.map (S.widthPrice p) - (∑ i, g i • -cls (w.plumeHull i)) +
    j • f.unitSlope • cls w.cloth.line

lemma pull_hullBill (p g j) :
    pull (w.yachtModel O h).gdSp
        (pull (w.watches_yacht O h).map (w.hullBill p g j)) =
      w.billY O h p g j := by
  rw [hullBill, billY]
  simp only [map_add, map_sub, map_sum, map_smul, map_neg]
  refine congrArg₂ (·+·) (congrArg₂ (·-·) ?_ ?_) ?_
  · rw [Special.hrz_eq _ h, ← pull_comp, ← pull_comp]
    exact DFunLike.congr_fun (pull_eq_of_arr ((w.yachtModel O h).yacht_one_sp h)
      ((w.yachtModel O h).yacht_one_sp_arr h)) _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_cls]
    rfl
  · rw [pull_cls]
    rfl

lemma smul_billY (a : ℝ) (p g j) :
    a • w.billY O h p g j = w.billY O h (a • p) (a • g) (a * j) := by
  simp only [billY, smul_add, smul_sub, map_smul, Finset.smul_sum, Pi.smul_apply,
    smul_eq_mul, mul_smul]

lemma aperture_ratio (i) (j : ℝ) :
    (j * f.unitSlope) * f.w.mult i = j / f.speed i := by
  have d : 0 < (f.w.D : ℝ) := Nat.cast_pos.mpr f.w.posD
  have b : 0 < (f.b i : ℝ) := Nat.cast_pos.mpr (f.b i).pos
  have e : (f.w.mult i : ℝ) * f.b i = f.w.D := by
    exact_mod_cast f.w.mult_mul i
  unfold unitSlope speed
  rw [div_div_eq_mul_div]
  field_simp
  rw [mul_assoc, e]

/-- Vertex class on the sail. -/
def billS (p g : S.Panel → ℝ) : EPicR (w.sailModel O h).special.gd :=
  (w.sailModel O h).special.hrz p - ∑ i, g i • w.ellS O h i

lemma pull_billS (p g) :
    pull (w.hoist O h).special.gdMap (w.billS O h p g) =
      (w.yachtModel O h).special.hrz p - ∑ i, g i • w.ellY O h i := by
  rw [billS, map_sub, Special.Map.pull_hrz _ h, map_sum]
  simp_rw [map_smul, ellY_eq]

lemma billY_U (p g j) :
    w.billY O h p g j = pull (w.hoist O h).special.gdMap (w.billS O h p g) +
      (j * f.unitSlope) • pull (w.yachtModel O h).gdSp (w.U O h).cl := by
  rw [billY, pull_billS, mul_smul, unit_bill]

lemma billY_V (p g g' : S.Panel → ℝ) (j i)
    (hi : g' i = g i + j / f.speed i)
    (hg : ∀ l, l ≠ i → g' l = g l) :
    w.billY O h p g j = pull (w.hoist O h).special.gdMap (w.billS O h p g') +
      (j * f.unitSlope) • pull (w.yachtModel O h).gdSp (w.V O h i).cl := by
  rw [billY_U, pull_billS, pull_billS, edge_bill, smul_add, ← add_assoc]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, aperture_ratio]
  have s : ((∑ l, g' l • w.ellY O h l) - ∑ l, g l • w.ellY O h l) =
      (j / f.speed i) • w.ellY O h i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [hi, add_smul, add_sub_cancel_left]
    · intro l _ hl; rw [hg l hl, sub_self]
    · simp
  rw [← s, ← add_sub_assoc, sub_add_cancel]

end Fan.Wrap
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
