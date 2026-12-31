module

public import OAI.NumberTheory.Langlands.Search.Upper.Estimates
public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Search.Upper.Billing
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GridCountable

/-!
# Leaf estimates

The remaining ingredient for individual levels is the reserve
bound: negligible hit by a join of levels. Pass to exact scores,
where all levels are on a common grid, to sum these hit probabilities.
-/

namespace OAI.NumberTheory.Langlands.Search.Upper

open Combinatorics.Langlands
open MeasureTheory Finset Filter

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

private theorem grid_hit {ι : Type} [Fintype ι] {X : Option ι → Score S}
    (h : Grid.Cogrid X) (a b : ℝ) :
    rk ((X none).ge a ⊓ (univ.sup fun i => (X (some i)).ge b)) ≤
      ∑ i, rk ((X none).ge a ⊓ (X (some i)).ge b) := by
  obtain ⟨G,r⟩ := h
  have p := (r none).event_ge a
  have q (i) := (r (some i)).event_ge b
  simp_rw [← (r none).cut_ge, ← fun i => (r (some i)).cut_ge b]
  simp only [Finset.sup_eq_iSup, mem_univ, iSup_true]
  rw [← G.cut_iUnion q, ← G.cut_inter p (UpperEvent.iUnion q),
    G.rk_cut (p.inter (UpperEvent.iUnion q)), Set.inter_iUnion]
  apply (measureReal_iUnion_fintype_le ..).trans
  exact sum_le_sum fun i _ => by rw [← G.cut_inter p (q i), G.rk_cut (p.inter (q i))]

variable [LiftResults]

private theorem reserve_hit {g n : ℕ} {p : Cfg g n} {H : Score L → Score S}
    (lift : IsGLift p.Λ H) (fine : Focus p) {z : ℝ} (zoom : Zoom p z 1)
    {y} (hy : IsSpike p y) {w} (down : gap w (level g n H y z) ≤ burr g n)
    (R : Finset (Score L)) (sz : #R ≤ T g n) (grid : gridTogether y R)
    (F : R → Score L) (range : ∀ i : R, i.val.InRange 0 1)
    (lo : ∀ i : R, predict p i.val y ≤ tolerance n)
    (proxy : ∀ i : R, Proxy g n i.val (F i)) :
    rk ((univ.sup (fun i => (H (F i)).ge (3*tolerance n))) ⊓ w) ≤
      (1+2*(T g n : ℝ)) * burr g n := by
  let levelR := fun i : R => (H i.val).ge (2*tolerance n)
  have hit :
      rk (level g n H y z ⊓ univ.sup levelR) ≤ ∑ i, rk (level g n H y z ⊓ levelR i) :=
    grid_hit (lift.props.cogrid
      (by rintro (_|i); exact hy.range.l2; exact (range i).l2) grid)
      (high g n z) (2*tolerance n)
  have hsum : (∑ _ : R, burr g n) ≤ T g n * burr g n := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (pos_burr ..).le
  have bound : rk (level g n H y z ⊓ univ.sup levelR) ≤ T g n * burr g n := by
    refine hit.trans ((sum_le_sum ?_).trans hsum)
    intro i _
    have h := zoom.prediction lift hy ((range i).mono (by norm_num) le_rfl)
    exact le_trans (rk_mono (inf_le_inf le_rfl
      (Score.ge_antitone _ (by linarith only [lo i])))) h.2
  rw [inf_comm]
  have charge : gap (univ.sup (fun i => (H (F i)).ge (3*tolerance n)))
      (univ.sup levelR) ≤ T g n * burr g n := by
    refine (gap_sup ..).trans ((sum_le_sum ?_).trans hsum)
    exact fun i _ =>
      (fine.proxy lift (range i).l2 (proxy i) (by linarith only [fine.blur])).2
  apply le_trans (sub_le_iff_le_add.mp ((sub_rk_le_gap ..).trans
    ((gap_inf₂ ..).trans (add_le_add down charge))))
  linarith only [bound]

public theorem clear {I : Type} (d : Setup I) (z : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ w in d.W.f,
      ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
        [CompleteLattice S] [Ranked S] [CutOK S] (H : Score L → Score S),
        IsGLift (d.cfg w).Λ H → Clear (d.cfg w) z δ H := by
  filter_upwards [focus d, zoom d (z-δ) one_pos,
    angle d (show z+δ/2 < z+δ by linarith),
    (degTol d).le (d.degConst (half_pos hp)) (by norm_num),
    protect d.degOne, protect d.degTwo, protect (d.degOne.add (d.degTwo.mul d.degT)),
    tariff d z] with w fine zoom angle tiny one two many bill
  rw [one_mul] at one
  rw [two_mul] at two
  intro L' S' _ _ _ _ _ _ H lift
  refine ⟨bill.high_range, ?_, ?_⟩
  · intro y y' hy close
    have down := (fine.proxy_ray lift hy.range.l2 close
      (show z-δ + _ ≤ z by linarith)).2
    obtain ⟨dist,small,budget⟩ := billing lift fine d.c_pos bill hy close
    refine ⟨dist,small,budget,down.trans one, ?_, ?_, ?_⟩
    · intro f hf
      exact (gap_triangle ..).trans ((add_le_add (angle.near lift hy hf)
        (fine.proxy_ray lift hy.range.l2 close (by linarith)).1).trans two)
    · intro f hf
      exact (gap_triangle ..).trans ((add_le_add down
        (zoom.prediction lift hy (hf.mono (by norm_num) le_rfl)).1).trans two)
    · intro R sz grid F range lo proxy
      exact (reserve_hit lift fine zoom hy down R sz grid F range lo proxy).trans many
  · intro f f' hf close a b h
    obtain ⟨l,r⟩ := fine.proxy lift hf.l2 close ((add_le_add le_rfl fine.blur).trans h)
    exact ⟨l.trans one,r.trans one⟩

end OAI.NumberTheory.Langlands.Search.Upper
