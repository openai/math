module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Kernel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.ApexPair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Band

/-!
# Length bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

omit [Nontrivial R] in
/-- All lit gives a reserve expense. -/
lemma bill_lit {S : Set Q.Row} {x} (peg : x ≤ a.peg none)
    (h : ∀ v ∈ S, x ≤ a.lit v) : x ≤ a.steep (a.charge S) := by
  classical
  let F := (Set.toFinite (a.row '' S)).toFinset
  have e : (F : Set _) = a.row '' S := Set.Finite.coe_toFinset _
  have small : (F.card : ℝ) ≤ Q.b := by
    rw [← Set.ncard_coe_finset,e]
    rw [Set.ncard_image_of_injective _ a.row_inj]; exact_mod_cast S.ncard_le_card
  let T (i) (v : S) :=
    (a.C i none).hot (a.unit i none) (a.line v) (a.heat none (2*a.e) i)
  have m : x ≤ a.zoom.see fun i => ⨅ v, T i v := by
    rw [a.zoom.see_meet]
    exact le_knot.mpr fun v => h v v.property
  refine (le_inf peg m).trans (a.zoom.monotone fun i => ?_)
  let q := a.unit i none
  let C := a.C i none
  let P := C.pivot q (a.e*q) ⊓ (⨅ v, T i v)
  have r := (a.sharp i none).sound
  have g (w) (hw : w ∈ F) :
      P ≤ C.hot q (R ∙ (nib .z + wav w)) (2*a.e*q) := by
    obtain ⟨v,b,rfl⟩ := show w ∈ a.row '' S from e ▸ (show w ∈ (F : Set _) from hw)
    exact inf_le_right.trans (iInf_le (T i) ⟨_,b⟩)

  have pp : P ≤ C.pivot q (a.e*q) := inf_le_left
  have w := r.finish pp (r.accumulate pp F g)
  rw [e] at w
  change P ≤ (C.X (a.charge S)).pos.ge ((spanLen (a.charge S)-Q.jump/4)*q)
  rw [sub_mul]
  refine w.trans (C.hot_mono ?_)
  have l : (F.card:ℝ) * (2*a.e+3*a.e) + a.e ≤ Q.jump / 4 :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_right small
      (by linarith [a.ep])) _) a.slack
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right l (show 0 ≤ q from (a.unit_pos ..).le))

variable {m : a.scene.Matches}

omit [Nontrivial R] in
lemma hull_ext (best : m.Best) {x : a.hall.F} {y} (f : a.scene.Horiz y)
    (le : x.val ≤ y) : ((a.hall.pair m).hull x).val ≤ y := by
  have s := a.hall.flat m (x:=a.slice y) (a.hall.horiz.inf f)
  have h := ((a.hall.optimal best).hull_le_flat s).mpr
    (show x ≤ a.slice y from le_inf x.property le)
  exact (show _ ≤ (a.slice y).val from h).trans inf_le_right

/-- Simultaneous support cost via the hidden window. -/
lemma quota (best : m.Best) (d : (a.hall.pair m).Diagonal a.crowd) {S}
    (h : (a.hall.pair m).Feasible a.crowd S) :
    Nat.card (Submodule.span R S) ≤ Nat.card R ^ Q.r := by
  by_contra! big
  obtain ⟨x,B⟩ := h
  have f := (a.hall.flat_iff best).mp B.flat
  have nx : x.val ≠ ⊥ := fun e => B.live (Subtype.ext e)
  obtain ⟨s,live⟩ := a.tank_cut nx
  let u := a.tankHi s
  let l := a.tankLo s
  have fu : a.scene.Flat u := a.flatH ..
  have fl : a.scene.Flat l := a.flatH' ..
  let y : a.hall.F := ⟨x.val ⊓ u.yes,
    show _ ≤ a.hall.full from inf_le_left.trans x.property⟩
  have yx : y ≤ x := show y.val ≤ x.val from inf_le_left
  have fy : a.scene.Horiz y.val := f.inf fu.1
  have sy : a.crowd.Splits y := a.slice_split fu (a.high_bed s) B.split rfl
  have ly : y.val ≤ a.hall.full := y.property
  let z := l.proj y.val
  have floor : z ≤ a.floor :=
    (l.proj_mono (ly.trans a.full_floor)).trans (Event.splits_pile (a.low_bed s)).proj_le
  have peg : z ≤ a.peg none :=
    (l.proj_mono (ly.trans a.full_peg)).trans (a.low_peg s).proj_le
  refine live (a.no_steep (a.charge_active S) (a.high_charge big)
    (fl.proj fy) floor (a.bill_lit peg (fun v hv => ?_)))
  have e := (a.hall.optimal best).support_hereditary d (a.hall.flat _ fy) sy v
  rw [inf_eq_right.mpr (yx.trans (B.cover v hv))] at e
  have low : l.proj (a.crowd.atom v ⊓ y).val ≤ a.lit v :=
    (l.proj_mono (inf_le_inf (a.crowd_note v none)
      (show y.val ≤ u.yes from inf_le_right))).trans (a.listen_tank ..)
  have r := a.hull_ext best (((a.lit_flat v).inf fl.1).sup fl.2)
    (x:=a.crowd.atom v ⊓ y) (Event.proj_le.mp low)
  rw [e] at r
  exact Event.proj_le.mpr r

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
