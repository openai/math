module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PanelGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# Explicit Funds for horizontal prices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG

variable {R : Roster} (S : Shape R)

def widthGap (w : S.Panel → ℝ) (j : S.Panel) : ℝ :=
  panelGap R.p (fun t => w ⟨j.1,t⟩) j.2

lemma ValidWidth.widthGap_pos {S : Shape R} {w : S.Panel → ℝ}
    (h : S.ValidWidth w) (j : S.Panel) : 0 < S.widthGap w j :=
  (h j.1).panelGap_pos j.2

lemma continuous_widthGap (j : S.Panel) : Continuous (fun w => S.widthGap w j) :=
  (continuous_panelGap j.2).comp (continuous_pi fun _ => continuous_apply _)

lemma widthGap_smul (r : ℝ) (w : S.Panel → ℝ) (j : S.Panel) :
    S.widthGap (r • w) j = r * S.widthGap w j :=
  panelGap_smul _ _ _

def destinationPrice (i : R.I) : (S.profile i).Panel → EPicR (S.gd 1)
  | .inl t => S.vertexClass i t.succ
  | .inr a => S.auxClass i a

lemma slotPrice_eq_gap (i w) :
    S.slotPrice i w = ∑ t, panelGap R.p w t • S.destinationPrice i t := by
  rw [Fintype.sum_sum_type]
  unfold panelGap destinationPrice vertexClass
  rw [legGap_price (Fact.out : R.p.Prime).one_lt]
  rfl

namespace Rooted
variable {S} {l : ℕ} (h : S.Rooted l) (hl : 1 ≤ (l : ℕ∞))

private lemma weak_sub {X : Space R.k} {G : GD X} {ι : Type} [Fintype ι] (a : ι → EPicR G)
    (ha : ∀ i, a i ∈ G.weak) (i) : (∑ j, a j) - a i ∈ G.weak := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  exact sum_mem fun j _ => ha j

include h

lemma destination (i t e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.pane i t e).dst.eqc).Budget R.p
      (EPicR.pull (S.forgetMap hl) (S.destinationPrice i t)) := by
  rcases t with t|t
  · exact h.vertex hl i t.succ e
  · exact h.aux hl i t e

lemma slotFunds (i) {w} (hw : S.SlotWidth i w) (t e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.pane i t e).dst.eqc).Funds R.p
      (EPicR.pull (S.forgetMap hl) (S.slotPrice i w)) (panelGap R.p w t) := by
  refine ⟨_, h.destination hl i t e, ?_⟩
  simp only [slotPrice_eq_gap, map_sum, map_smul]
  apply weak_sub (R := R) _ _ t
  exact fun s => (S.gd l).weak.smul_mem (hw.panelGap_pos s).le
    (h.destination hl i s ((S.profile i).step s).factor).weak

lemma widthFunds {w} (hw : S.ValidWidth w) (j : S.Panel) (e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.pane j.1 j.2 e).dst.eqc).Funds R.p
      (EPicR.pull (S.forgetMap hl) (S.widthPrice w)) (S.widthGap w j) := by
  refine (h.slotFunds hl j.1 (hw j.1) j.2 e).mono ?_
  rw [show S.widthPrice w = ∑ i, S.slotPrice i (fun t => w ⟨i,t⟩) from rfl, map_sum]
  exact weak_sub (R := R) _ (fun i => h.slot hl i (hw i)) j.1

variable {O : Layer S} (X : Special O) (hi : (l : ℕ∞) ≤ O.level)

omit h in
private lemma over :
    X.low hi ≫ S.forget hl = X.low (hl.trans hi) := by
  ext _ x : 2
  exact S.forget_forget ..

omit h in
private lemma arr :
    (X.lowMap hi).arr ≫ (S.forgetMap hl).arr = (X.lowMap (hl.trans hi)).arr :=
  (congrArg GD.Map.arr ((X.equivariant_low hi).gd_trans (S.equivariant_forget hl))).symm.trans
    (Reframe.Equivariant.gd_congr _ _ (over ..))

omit h in
private lemma both (P : ∀ {f}, GD.Map X.gd (S.gd 1) f → Prop)
    (hp : P ((X.lowMap hi).trans (S.forgetMap hl))) : P (X.lowMap (hl.trans hi)) := by
  suffices ∀ {f g} (a : X.gd.Map (S.gd 1) f) (b : X.gd.Map (S.gd 1) g)
      (_ : P a) (_ : f = g) (_ : a.arr = b.arr),
      @P g b from this _ _ hp (over ..) (arr ..)
  rintro f g a b p rfl e
  cases a; cases b; cases e; exact p

omit h in
private lemma special {M : EQC (S.gd 1)} {c : EPicR (S.gd 1)} {δ : ℝ}
    (hm : ((EQC.pull (S.forgetMap hl)).obj M).Funds R.p (EPicR.pull (S.forgetMap hl) c) δ) :
    ((EQC.pull (X.lowMap (hl.trans hi))).obj M).Funds R.p
      (EPicR.pull (X.lowMap (hl.trans hi)) c) δ := by
  apply both hl X hi (fun g => ((EQC.pull g).obj M).Funds R.p (EPicR.pull g c) δ)
  rw [EPicR.pull_comp]
  exact hm.pull (X.lowMap hi)

lemma horizontalSlot (i) {w} (hw : S.SlotWidth i w) (t e) :
    ((EQC.pull (X.lowMap (hl.trans hi))).obj (S.pane i t e).dst.eqc).Funds R.p
      (EPicR.pull (X.lowMap (hl.trans hi)) (S.slotPrice i w)) (panelGap R.p w t) :=
  special hl X hi (h.slotFunds hl i hw t e)

lemma horizontal {w} (hw : S.ValidWidth w) (j : S.Panel) (e) :
    ((EQC.pull (X.lowMap (hl.trans hi))).obj (S.pane j.1 j.2 e).dst.eqc).Funds R.p
      (X.hrz w) (S.widthGap w j) := by
  rw [X.hrz_eq (hl.trans hi)]
  exact special hl X hi (h.widthFunds hl hw j e)

end Rooted

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
