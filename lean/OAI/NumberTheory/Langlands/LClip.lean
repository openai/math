module

public import OAI.NumberTheory.Langlands.BLForm
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.LGap
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Window images and clipping forms

In an interval `L ≤ M`, on a d-window chart for M, the image of L
corresponds to the lattice `L ⊔ M.shift (-d)`. In particular
`wgap d M L` is exactly the bounded gap on this clip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}


namespace LForm

open CategoryTheory.Langlands

open bip BL BF

variable {L M N : LForm P}

/-- Image of a subform on a d-window. -/
def Chart.slice (a : M.Chart A) (h : L ≤ M) (d : ℝ) : Sb (win d A) :=
  ((win d).map (leMap L.chart a h)).range

theorem Chart.slice_eq (a : M.Chart A) (h : L ≤ M) (b : L.Chart B) (d : ℝ) :
    a.slice h d = ((win d).map (leMap b a h)).range := by
  let e := L.chart.bridge b
  have k : leMap L.chart a h = e.hom ≫ₐ leMap b a h :=
    (leMap_trans le_rfl h L.chart b a).symm
  rw [Chart.slice, k, AF.map_seq]
  exact ((win d).iso e).hom_epic.range_seq _

theorem lift_inr {M : LForm Q} (a : L.Chart A) (b : M.Chart B) :
    (L.integral_inr M).lift b (a.sum b) = inr := by
  rw [Integral.lift_eq]; exact inr_map a.iso.hom b.iso.hom

theorem Integral.lift_neg {N : LForm Q} (a : L.Chart A) (b : N.Chart B)
    {f : Mor P Q} (h : L.Integral N f) :
    h.neg.lift a b = -h.lift a b := by
  rw [Integral.lift_eq, AF.map_neg, Mor.neg_seq, h.gen_lift, Mor.seq_neg]

theorem Chart.slice_sup (a : M.Chart A) (h : L ≤ M) (k : N ≤ M) (d : ℝ) :
    a.slice (sup_le h k) d = a.slice h d ⊔ a.slice k d := by
  let b := L.chart.sum N.chart
  let c := (L ⊔ N).chart
  let hu := (sup_proj L N).integral
  let hv := (le_iff ..).mp (sup_le h k)
  let u := hu.lift b c
  let v := hv.lift c a
  have e1 : inl ≫ₐ u ≫ₐ v = leMap L.chart a h := by
    rw [show u ≫ₐ v = _ from (Integral.lift_seq b c a hu hv).symm,
      ← lift_inl L N L.chart N.chart]
    exact Integral.lift_seq_of _ _ _ _ _ _ (by simp)
  have e2 : inr ≫ₐ u ≫ₐ v = -leMap N.chart a k := by
    rw [show u ≫ₐ v = _ from (Integral.lift_seq b c a hu hv).symm,
      ← lift_inr L.chart N.chart, leMap, ← Integral.lift_neg]
    exact Integral.lift_seq_of _ _ _ _ _ _ (by simp)
  have e : (win d).map (u ≫ₐ v) =
      desc ((win d).map (leMap L.chart a h)) (- (win d).map (leMap N.chart a k)) := by
    -- win strictly preserves desc
    rw [← AF.map_neg, ← e1, ← e2, AF.map_seq _ inl, AF.map_seq _ inr]
    exact (desc_eta _).symm
  have heu : ((win d).map u).Epic :=
    (sup_proj L N).strictEpi (short_diag P).epic b c d
  change ((win d).map v).range = _
  rw [← heu.range_seq, ← AF.map_seq, e, range_desc, Mor.range_neg]
  rfl

theorem floor_le (L : LForm P) {d : ℝ} (hd : 0 ≤ d) : L.shift (-d) ≤ L := by
  simpa using L.shift_mono (neg_nonpos.mpr hd)

theorem floor_leMap (a : M.Chart A) {d : ℝ} (hd : 0 ≤ d) :
    leMap (a.shift (-d)) a (floor_le M hd) = tau d A := by
  rw [leMap, Integral.lift_eq, gen_tau, Chart.shift_hom, tau_nat, Mor.seq_aid,
    tauIso_neg, IsoA.symm_inv, tauIso_hom hd]

theorem Chart.slice_floor (a : M.Chart A) {d : ℝ} (hd : 0 ≤ d) :
    a.slice (floor_le M hd) d = ⊥ := by
  rw [a.slice_eq _ (a.shift (-d)), floor_leMap _ hd, FB.win_tau, tau_win]
  simp

namespace Chart

/-- New chart after moving within bounded lattices. -/
def rebase (a : M.Chart A) (T : BL A) : (a.put T).Chart T.model :=
  ((baseChart T.model).reframe (bisoGen T.chart)).reframe a.iso

theorem rebase_iso (a : M.Chart A) (T : BL A) :
    (a.rebase T).iso = (bisoGen T.chart).trans a.iso := by
  change ((IsoA.refl _).trans _).trans _ = _
  rw [IsoA.refl_trans]

theorem put_rebase (a : M.Chart A) (T : BL A) (U : BL T.model) :
    (a.rebase T).put U = a.put (act T.chart U) := by
  rw [put, rebase_iso, put, toForm_act, reframe_trans]

theorem bd_leMap (a : M.Chart A) (T : BL A) (h : a.put T ≤ M) :
    (bd C).map (leMap (a.rebase T) a h) = T.chart.hom := by
  apply bmapGen_injective
  rw [bmapGen_bd]
  apply a.iso.hom_isIso.cancel_right.mp
  rw [leMap, Integral.gen_lift, rebase_iso, Mor.seq_aid]
  rfl

theorem ofSb_slice_put (a : M.Chart A) (T : BL A) (h : a.put T ≤ M)
    {d : ℝ} (hd : 0 ≤ d) :
    ofSb (a.slice h d) = T ⊔ (BL.base _).move (-d) := by
  rw [slice_eq _ _ (a.rebase T), ofSb_range hd, bd_leMap]
  exact eq_of_forall_ge_iff fun _ => by rw [BF.push_le, sup_le_iff, ← act_le, chart_act]

theorem put_slice_near (a : M.Chart A) (h : L ≤ M) (hn : Near M L)
    {d : ℝ} (hd : 0 ≤ d) :
    a.put (ofSb (a.slice h d)) = L ⊔ M.shift (-d) := by
  obtain ⟨T,rfl⟩ := a.exists_put hn
  rw [ofSb_slice_put _ _ _ hd, put_sup, put_move, put_base]

theorem put_slice (a : M.Chart A) (h : L ≤ M) {d : ℝ} (hd : 0 ≤ d) :
    a.put (ofSb (a.slice h d)) = L ⊔ M.shift (-d) := by
  have k := sup_le h (floor_le M hd)
  have hn : Near M (L ⊔ M.shift (-d)) :=
    ⟨⟨d, by
        simpa using shift_le (show M.shift (-d) ≤ L ⊔ M.shift (-d) from le_sup_right) d⟩,
     ⟨0, by rw [shift_zero]; exact k⟩⟩
  have e := a.put_slice_near k hn hd
  rwa [sup_eq_left.mpr le_sup_right, slice_sup _ h (floor_le M hd), slice_floor _ hd,
    sup_bot_eq] at e

theorem wgap_slice (a : M.Chart A) (h : L ≤ M) {d : ℝ} (hd : 0 ≤ d) :
    wgap d M L = (len C).bGap (BL.base A) (ofSb (a.slice h d)) := by
  apply add_left_cancel (a := (len C).sb (a.slice h d))
  have k := le_ofSb hd (a.slice h d)
  rw [← Length.bGap_ofSb, ← Length.bGap_add _ (ofSb_le _) (inf_le_right.trans k),
    Length.bGap_win, Length.bGap_ofSb, add_comm, a.win_len, wgap_defect h]
  exact defect_add_rk h L.chart a d


/-- Window gap on all bounded pairs (explicit clipping of the meet). -/
theorem wgap_put (a : M.Chart A) (T U : BL A) {d : ℝ} (hd : 0 ≤ d) :
    wgap d (a.put T) (a.put U) = (len C).bGap T ((T ⊓ U) ⊔ T.move (-d)) := by
  let b := a.rebase T
  have h : a.put (T ⊓ U) ≤ a.put T := (put_le _).mpr inf_le_left
  rw [← wgap_inf, ← put_inf, b.wgap_slice h hd, ← bGap_act T.chart, chart_act]
  have k := b.put_slice h hd
  change (a.rebase T).put _ = _ at k
  rw [put_rebase, ← put_move, ← put_sup] at k
  rw [a.put_injective k]

open Filter Topology
open scoped ENNReal

theorem egap_put (a : M.Chart A) (T U : BL A) :
    egap (a.put T) (a.put U) = ENNReal.ofReal ((len C).bGap T U) := by
  apply tendsto_nhds_unique (tendsto_wgap ..)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨s,hs⟩ := T.exists_le_move (T ⊓ U)
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (0:ℝ)] with d hd hd'
  have k : T.move (-d) ≤ T ⊓ U := by
    simpa using move_mono hs (neg_le_neg hd)
  rw [wgap_put _ _ _ hd',sup_eq_left.mpr k, Length.bGap_inf]

end Chart

open Filter Topology
open scoped ENNReal

theorem wgap_eq_egap (h : L ≤ M) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (wgap d M L) = egap M (L ⊔ M.shift (-d)) := by
  have k := M.chart.egap_put (BL.base _) (ofSb (M.chart.slice h d))
  rw [Chart.put_base, M.chart.put_slice h hd, ← M.chart.wgap_slice h hd] at k
  exact k.symm

/-- Tail relation for the window gap. -/
theorem egap_tail (L M : LForm P) {d : ℝ} (hd : 0 ≤ d) :
    egap L M = ENNReal.ofReal (wgap d L M) + egap (L.shift (-d)) M := by
  have h := floor_le L hd
  rw [← egap_inf L M, egap_add le_sup_left (sup_le inf_le_left h),
    ← wgap_inf, wgap_eq_egap inf_le_left hd]
  congr 1
  rw [sup_comm, egap_sup, ← egap_inf _ (L ⊓ M),
    ← inf_assoc, inf_eq_left.mpr h, egap_inf]

theorem nakayama (h : L ≤ M) (k : ∀ d : ℝ, 0 ≤ d → M ≤ L ⊔ M.shift (-d)) : L = M := by
  refine le_antisymm h (egap_eq_zero.mp (tendsto_nhds_unique (tendsto_wgap ..) ?_))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
  rw [wgap_eq_egap h hd, egap_eq_zero.mpr (k d hd)]

theorem tendsto_egap_tail (h : egap L M ≠ ∞) :
    Tendsto (fun d => egap (L.shift (-d)) M) atTop (𝓝 0) := by
  have k := ENNReal.Tendsto.sub (tendsto_const_nhds (x := egap L M)) (tendsto_wgap L M)
    (Or.inl h)
  rw [tsub_self] at k
  refine k.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
  rw [egap_tail L M hd, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

theorem Near.edist_ne_top (h : Near L M) : edist L M ≠ ∞ := by
  obtain ⟨T,rfl⟩ := L.chart.exists_put h
  have h' : edist (L.chart.put (BL.base _)) (L.chart.put T) ≠ ∞ := by
    rw [edist_eq,Chart.egap_put,Chart.egap_put]
    simp
  simpa using h'

/-- Clip L between ±d shifts of M. -/
def clip (L M : LForm P) (d : ℝ) : LForm P :=
  (L ⊓ M.shift d) ⊔ M.shift (-d)

theorem near_clip (L M : LForm P) (d : ℝ) : Near M (L.clip M d) :=
  ⟨⟨d,by simpa using shift_le (show M.shift (-d) ≤ L.clip M d from le_sup_right) d⟩,
   ⟨max d (-d), sup_le (inf_le_right.trans (M.shift_mono (le_max_left ..)))
     (M.shift_mono (le_max_right ..))⟩⟩

theorem edist_clip_le (L M : LForm P) (d : ℝ) :
    edist (L.clip M d) L ≤ egap (M.shift (-d)) L + egap (L.shift (-d)) M := by
  rw [edist_eq, clip]
  apply add_le_add
  · rw [← egap_sup (M.shift _) L, sup_comm (M.shift _) L]
    exact egap_mono (sup_le_sup inf_le_left le_rfl) le_rfl
  · rw [← egap_shift (L.shift _) M d, shift_neg_shift, ← egap_inf L (M.shift d)]
    exact egap_mono le_rfl le_sup_left

theorem tendsto_clip (h : edist L M ≠ ∞) : Tendsto (L.clip M) atTop (𝓝 L) := by
  rw [edist_eq, ENNReal.add_ne_top] at h
  rw [tendsto_iff_edist_tendsto_0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le)
    (edist_clip_le L M)
  simpa using (tendsto_egap_tail h.2).add (tendsto_egap_tail h.1)

end LForm

namespace BL

open BF

theorem toForm_push (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    (push f L M).toForm = LForm.push (bmapGen f) L.toForm M.toForm := by
  have h : LForm.push (bmapGen f) L.toForm M.toForm ≤ (push f L M).toForm := by
    rw [LForm.push_le, integral_toForm, toForm_le]
    exact ⟨sends_push _ _ _, le_push ..⟩
  obtain ⟨T,ht⟩ := orderConvex (LForm.le_push _ _ _) h
  refine le_antisymm ?_ h
  rw [← ht,toForm_le,push_le,← integral_toForm,← toForm_le,ht]
  exact ⟨LForm.integral_push _ _ _,LForm.le_push _ _ _⟩

theorem toForm_pull (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    (pull f L M).toForm = LForm.pull (bmapGen f) L.toForm M.toForm := by
  have h : (pull f L M).toForm ≤ LForm.pull (bmapGen f) L.toForm M.toForm := by
    rw [LForm.le_pull, integral_toForm, toForm_le]
    exact ⟨pull_le .., sends_pull _ _ _⟩
  obtain ⟨T,ht⟩ := orderConvex h (LForm.pull_le _ _ _)
  refine le_antisymm h ?_
  rw [← ht,toForm_le,le_pull,← integral_toForm,← toForm_le,ht]
  exact ⟨LForm.pull_le _ _ _,LForm.integral_pull _ _ _⟩

end BL
end OAI.NumberTheory.Langlands
