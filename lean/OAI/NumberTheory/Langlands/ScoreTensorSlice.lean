module

public import OAI.NumberTheory.Langlands.IndepPair.PairSlice
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Slicing tensor scores

The strict-threshold formula as a staircase of rectangles can also be
intersected with **any** rectangle: add the two cuts to the grids of
the two scores separately and tensor these new grids. This lets us
restrict to subquotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

theorem RankIcc.cut_eq_iSup {a b : L} (h : a ≤ b) {ι : Sort*} {x : L}
    {g : ι → RankIcc h} {y : ι → L}
    (hx : x ⊓ b = ⨆ i, y i)
    (hg : ∀ i, (g i).val = y i ⊔ a) :
    cut h x = ⨆ i, g i := by
  apply le_antisymm
  · rw [le_def, val_cut, hx]
    refine sup_le (iSup_le fun i => ?_) (lower _)
    have : y i ≤ (g i).val := by rw [hg]; exact le_sup_left
    exact this.trans ((le_def ..).mp (le_iSup g i))
  · refine iSup_le fun i => ?_
    rw [le_def, val_cut, hg, hx]
    exact sup_le_sup (le_iSup _ _) le_rfl

namespace IndepPair

variable (P : IndepPair L M N) (F : Score L) (G : Score M)

theorem inf_rect_gt_tensor (t : ℝ) (a : L) (b : M) :
    (P.tensor F G).gt t ⊓ P.rect a b =
      ⨆ q : ℚ, P.rect (F.gt (t - q) ⊓ a) (G.gt q ⊓ b) := by
  let A := F.pairGrid (.ind a)
  let B := G.pairGrid (.ind b)
  let K := P.tensorGrid A B
  let s := {p : ℝ × ℝ | 1 ≤ p.2}
  let u (r : ℝ) := {p : ℝ × ℝ | r < p.1}
  let v := {p : (ℝ × ℝ) × (ℝ × ℝ) | t < p.1.1 + p.2.1}
  have hf := F.realizes_fst (.ind a)
  have hg := G.realizes_fst (.ind b)
  have hk := hf.tensor P hg
  have hs : UpperEvent s := (F.realizes_snd (.ind a)).event_ge 1
  have hu (r) : UpperEvent (u r) := hf.event_gt r
  have ha : A.cut s = a := by simpa [not_le.mpr zero_lt_one] using (F.realizes_snd (.ind a)).cut_ge 1
  have hb : B.cut s = b := by simpa [not_le.mpr zero_lt_one] using (G.realizes_snd (.ind b)).cut_ge 1
  have r : K.cut (s ×ˢ s) = P.rect a b :=
    (P.cut_tensorGrid_prod A B hs hs).trans (congrArg₂ P.rect ha hb)
  have hv : UpperEvent v := hk.event_gt t
  have kv : K.cut v = (P.tensor F G).gt t := hk.cut_gt t
  have event : v ∩ (s ×ˢ s) = ⋃ q : ℚ, (u (t - q) ∩ s) ×ˢ (u q ∩ s) := by
    ext p
    constructor
    · rintro ⟨(hp : t < p.1.1 + p.2.1), hx, hy⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_iff_lt_add'.mpr hp)
      exact mem_iUnion.mpr
        ⟨q, ⟨sub_lt_iff_lt_add.mpr (sub_lt_iff_lt_add'.mp hq), hx⟩, hq', hy⟩
    · intro h
      obtain ⟨q, ⟨(hp : t - q < p.1.1), hx⟩, (hq : (q : ℝ) < p.2.1), hy⟩ := mem_iUnion.mp h
      exact ⟨(sub_lt_iff_lt_add.mp hp).trans (add_lt_add_right hq _), hx, hy⟩
  rw [← r, ← kv, ← K.cut_inter hv (hs.prod hs), event,
    K.cut_iUnion (fun q => ((hu _).inter hs).prod ((hu _).inter hs))]
  refine iSup_congr fun q => (P.cut_tensorGrid_prod A B ((hu _).inter hs)
    ((hu _).inter hs)).trans ?_
  rw [A.cut_inter (hu _) hs, B.cut_inter (hu _) hs, ha, hb]
  exact congrArg₂ P.rect (congrArg (· ⊓ a) (hf.cut_gt _)) (congrArg (· ⊓ b) (hg.cut_gt _))

theorem gt_tensor_rat (t : ℝ) :
    (P.tensor F G).gt t = ⨆ q : ℚ, P.rect (F.gt (t - q)) (G.gt q) := by
  simpa using P.inf_rect_gt_tensor F G t ⊤ ⊤


/-- Slicing just the left factor. -/
theorem slice_tensor_left {a b : L} (h : a ≤ b) :
    (P.tensor F G).slice (P.left_mono h) = (P.sliceLeft h).tensor (F.slice h) G := by
  apply Score.ext_gt
  intro t
  have r := P.inf_rect_gt_tensor F G t b ⊤
  simp only [rect_top, inf_top_eq] at r
  rw [gt_tensor_rat, Score.gt_slice]
  refine RankIcc.cut_eq_iSup _ r ?_
  intro q
  rw [val_rect_sliceLeft, Score.gt_slice, RankIcc.val_cut, sup_rect, sup_assoc,
    sup_eq_right.mpr (show P.rect a (G.gt q) ≤ P.left a from inf_le_left)]

/-- Slicing to a rectangle cell. -/
theorem slice_tensor_cell {a b : L} {c d : M} (h : a ≤ b) (k : c ≤ d) :
    (P.tensor F G).slice (P.cell_le h k) =
      (P.slice h k).tensor (F.slice h) (G.slice k) := by
  apply Score.ext_gt
  intro t
  rw [gt_tensor_rat, Score.gt_slice]
  refine RankIcc.cut_eq_iSup _ (P.inf_rect_gt_tensor ..) ?_
  intro q
  rw [val_rect_slice, Score.gt_slice, Score.gt_slice, RankIcc.val_cut, RankIcc.val_cut]
  let x := F.gt (t - q) ⊓ b
  let y := G.gt q ⊓ d
  let r := P.rect a d ⊔ P.rect b c
  change P.rect (x ⊔ a) (y ⊔ c) ⊔ r = P.rect x y ⊔ r
  have hx : P.rect x c ≤ r := (P.rect_mono inf_le_right le_rfl).trans le_sup_right
  have hy : P.rect a (y ⊔ c) ≤ r :=
    (P.rect_mono le_rfl (sup_le inf_le_right k)).trans le_sup_left
  rw [sup_rect, sup_assoc, sup_eq_right.mpr hy, rect_sup, sup_assoc, sup_eq_right.mpr hx]

end OAI.NumberTheory.Langlands.IndepPair
