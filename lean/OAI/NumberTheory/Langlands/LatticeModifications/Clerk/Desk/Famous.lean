module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Speaker
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Photo
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
/-!
# Public speakers

For a good client the display at the Wheel desk can be observed in
the BL film. Gap equality follows literally from Era cost display
(using strictness and visibility, in particular to pass from actual
gap convergence to gap in the short-window film). This identifies all
the relevant chops too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk

open Filter PIT Supply Custodian LongBridge
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {U : UFrame I} {h : Holders p} {S : Type*}

abbrev hall (U : UFrame I) (p : Lamps M) : Fog I := { U := U, p i := (p i).film }

variable (d : Desk U h S) (x : Client M)

/-- Dial of the desk. -/
def dial : Dial (hall U p) where
  W := d.W
  key i k := d.key k i

/-- Validity, also asking strict dial. -/
structure Famous (m : ℝ) : Prop extends d.Listens x m where
  strict : d.dial.Valid

variable [Serre.Available.{0}]

abbrev screens (a : S → ℝ) := (hall U p).fuse.cut (d.wordCut x a)

abbrev ballad (a : S → ℝ) := d.dial.photo (d.wordCut x a)

variable {d x} {m : ℝ} {a b : S → ℝ} {A B : x.Cuts p}

namespace Famous

open Epic.Crate
variable (z : d.Famous x m)
include z

omit [Serre.Available] in
lemma visible (ha : SmallFee a) : d.dial.Visible (d.wordCut x a) := by
  obtain ⟨k,hk,h⟩ := ha.bound
  exact ⟨k,hk,z.toListens.below_key h⟩

lemma thick (ha : SmallFee a) : d.dial.Thick (d.screens x a) :=
  z.strict.thick (z.visible ha)

lemma flat : d.dial.Flat ((hall U p).fuse.obj (x.obj p)) :=
  z.strict.flat_linear _ _ fun _ ht =>
    (z.toListens.linear ht).congr fun _ => (div_one _).symm

lemma below (ha : SmallFee a) : d.ballad x a ≤ BL.base _ :=
  z.flat.photo_le (z.visible ha)

lemma get (ha : SmallFee a) : d.dial.get (d.ballad x a) = d.screens x a :=
  z.flat.get_photo (z.visible ha)

lemma penalty (ha : SmallFee a) (hb : SmallFee b) :
    gap (d.ballad x a) (d.ballad x b) = m * (d.bill x (a ⊔ b) - d.bill x a) :=
  tendsto_nhds_unique (z.flat.photo_gap (z.visible ha) (z.visible hb))
    ((z.toListens.display_gap (z.toListens.writes ha) (z.toListens.writes hb)).congr
      fun _ => (div_one _).symm)

lemma anti (ha : SmallFee a) (hb : SmallFee b) (h : a ≤ b) :
    d.ballad x b ≤ d.ballad x a := by
  rw [← gap_eq_zero,z.penalty hb ha,sup_eq_left.mpr h,sub_self,mul_zero]

omit [Serre.Available] z in
private lemma cost_bound (g : Fog I) (X : g.sky) (i : I) : g.cost X i ≤ price g i (X i) := by
  rw [price_next]
  exact le_add_of_nonneg_right (price_nonneg ..)

private lemma agrees_le (u : d.Writes x a A) (v : d.Writes x a B) :
    (hall U p).fuse.cut A ≤ (hall U p).fuse.cut B := by
  rw [Fog.cut_le]
  have t := z.toListens.display_gap u v
  rw [sup_idem,sub_self,mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun i => ?_) ?_
  · rw [cost_worth]; exact worth_nonneg ..
  intro i
  apply (cost_bound _ _ i).trans
  exact ((worth_defect ..).symm.trans (div_one _)).le

lemma agrees (u : d.Writes x a A) : d.screens x a = (hall U p).fuse.cut A :=
  let v := z.toListens.writes u.small
  le_antisymm (z.agrees_le v u) (z.agrees_le u v)

lemma screens_zero : d.screens x 0 = ⊤ := by
  rw [z.agrees z.toListens.writes_top]
  exact (hall U p).fuse.cut_top _

lemma screens_inf (ha : SmallFee a) (hb : SmallFee b) :
    d.screens x (a ⊔ b) = d.screens x a ⊓ d.screens x b := by
  rw [z.agrees ((z.toListens.writes ha).inf (z.toListens.writes hb))]
  exact (hall U p).fuse.cut_inf ..

lemma screens_pull (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    d.screens x (eraseFee a k) = (d.dial.τ k _).pull (d.screens x a) := by
  rw [z.agrees (z.toListens.writes_pull (z.toListens.writes ha) hk)]
  exact z.strict.cut_pull _ hk

lemma screens_const {k : ℝ} (hk : 0 ≤ k) :
    d.screens x (fun _ => k) = d.dial.slab _ k := by
  rw [z.agrees (z.toListens.writes_key hk)]
  exact z.strict.cut_range _ hk

lemma antitone (ha : SmallFee a) (hb : SmallFee b) (h : a ≤ b) :
    d.screens x b ≤ d.screens x a := by
  rw [← inf_eq_left, ← z.screens_inf hb ha, sup_eq_left.mpr h]

lemma screens_push (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    d.screens x (a + fun _ => k) = (d.dial.τ k _).push (d.screens x a) := by
  let b := a + fun _ => k
  have hb : SmallFee b := ha.add (.const hk)
  have le : d.screens x b ≤ d.dial.slab _ k := by
    rw [← z.screens_const hk]
    exact z.antitone (.const hk) hb (fun i => le_add_of_nonneg_left (ha.nonneg i))
  have t := z.screens_pull hb hk
  have e : eraseFee b k = a := by
    funext i
    change max _ _ = _
    simp only [b,Pi.add_apply,add_sub_cancel_right]
    exact max_eq_right (ha.nonneg _)
  rw [e] at t
  rw [t,Mor.push_pull]
  exact (inf_eq_left.mpr le).symm

lemma ballad_zero : d.ballad x 0 = BL.base _ := by
  change d.dial.lat (d.screens x 0) = _
  rw [z.screens_zero,z.flat.lat_top]

lemma ballad_inf (ha : SmallFee a) (hb : SmallFee b) :
    d.ballad x (a ⊔ b) = d.ballad x a ⊓ d.ballad x b := by
  change d.dial.lat (d.screens x (a ⊔ b)) = _
  rw [z.screens_inf ha hb]
  exact z.flat.lat_inf (z.thick ha) (z.thick hb)

lemma ballad_push (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    d.ballad x (a + fun _ => k) = (d.ballad x a).move (-k) := by
  change d.dial.lat (d.screens x _) = _
  rw [z.screens_push ha hk]
  exact z.flat.lat_push hk (z.thick ha)

lemma clip (ha : SmallFee a) (hb : SmallFee b) {k : ℝ} (hk : 0 ≤ k) :
    d.ballad x (a ⊔ eraseFee b k) = d.ballad x a ⊓ (d.ballad x b).move k := by
  change d.dial.lat (d.screens x _) = _
  have he := (z.toListens.writes_pull (z.toListens.writes hb) hk).small
  rw [z.screens_inf ha he,z.screens_pull hb hk]
  exact z.flat.lat_clip hk (z.thick ha) (z.thick hb)

lemma expense (ha : SmallFee a) :
    gap (BL.base _) (d.ballad x a) = m * d.bill x a := by
  rw [← z.ballad_zero,z.penalty .zero ha,sup_eq_right.mpr ha.nonneg,
    z.toListens.bill_zero,sub_zero]

end Famous
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk
