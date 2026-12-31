module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Half
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Local centering and half-depth sign
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open _root_.MeasureTheory Filter

variable {K : Sky} {S : Static} (F : Surface K S)
  {A B : Alphabet} {X Y : Shape K}

/-- Centered on every subdomain, in either ranking. -/
def Centered (x : (F.slot X).Flag A) : Prop :=
  ∀ ⦃Y : Shape K⦄ (m : Y.Mask X), ((F.res m).flag x).mean = 0

/-- Sign testing membership in the first half. -/
def signHalf (X : Shape K) : (F.slot X).Flag A :=
  ((Score2.ind (F.half X)).scale 2).addConst (-1)

namespace Centered

variable {F} {x y : (F.slot X).Flag A}

theorem mean (hx : F.Centered x) (hf : F.SlotLaw) : x.mean = 0 := by
  simpa only [hf.res_refl, Beam.flag_id] using hx (Shape.Mask.refl X)

theorem res (hx : F.Centered x) (hf : F.SlotLaw) (m : Y.Mask X) :
    F.Centered ((F.res m).flag x) := by
  intro Z n
  rw [← Beam.flag_comp, ← hf.res_trans]
  exact hx _

theorem run (hx : F.Centered x) (f : Port A B) :
    F.Centered ((F.slot X).run f x) := by
  intro Y m
  rw [Beam.flag_run, Rack.mean_run, hx m]

theorem add (hx : F.Centered x) (hy : F.Centered y) (hf : F.SlotLaw) :
    F.Centered (x + y) := by
  intro Y m
  rw [(hf.res_exact m).flag_add, Score2.toScore_add,
    Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1, hx m, hy m, add_zero]

theorem scale (hx : F.Centered x) {c : ℝ} (hc : 0 ≤ c) :
    F.Centered (x.scale c) := by
  intro Y m
  rw [Beam.flag_scale, Score2.toScore_scale, Score.mean_scale _ hc, hx m, mul_zero]

end Centered

@[simp] theorem centered_zero : F.Centered (0 : (F.slot X).Flag A) := by
  intro Y m
  simp

theorem centered_play (X : Shape K) (x : S.Flag A) (hx : x.mean = 0) :
    F.Centered ((F.slot X).play x) := by
  intro Y m
  rw [Beam.flag_play, Screen.mean_play, hx, mul_zero]

namespace SlotLaw

variable {F} (hf : F.SlotLaw)
include hf

theorem mean_reduce (X : Shape K) (x : F.board.Flag A) :
    ((F.reduce X).flag x).mean = (F.slot X).rank * x.mean := by
  rw [(Score.mean_by_layer (Score2.l2 _).l1).2, (Score.mean_by_layer x.l2.l1).2,
    ← integral_const_mul]
  congr 1
  ext t
  dsimp only
  rw [Beam.ge_flag, hf.rk_reduce, Rack.rk_top, Rack.rk_top, hf.board_rank]
  split <;> ring

theorem centered_reduce (X : Shape K) (x : F.board.Flag A) (hx : x.mean = 0) :
    F.Centered ((F.reduce X).flag x) := by
  intro Y m
  rw [← Beam.flag_comp, hf.res_reduce, hf.mean_reduce, hx, mul_zero]

theorem centered_iff_proj {ι : Type} [Fintype ι] {U : ι → Shape K} (p : X.Partition U)
    (x : (F.slot X).Flag A) :
    F.Centered x ↔ ∀ i, F.Centered ((F.proj p i).flag x) := by
  refine ⟨fun hx i => hx.res hf (p.mask i), ?_⟩
  intro h Y m
  let s := {z | Y.thick z ≠ 0}
  have hs : MeasurableSet s := Y.thick.measurable (measurableSet_singleton 0).compl
  let V (i) : Shape K := ⟨Y.side, (U i).thick.restrict hs⟩
  have n (i) : (V i).Mask (U i) := Eventually.of_forall fun z => by
    by_cases hz : z ∈ s <;> simp [V, hz]
  have q : Y.Partition V := by
    refine ⟨fun _ => rfl, fun i => ?_, ?_⟩
    · filter_upwards [(n i).trans (p.mask i), m] with z hz hz'
      intro h
      have hzs : z ∈ s := of_not_not fun hz' => h (by simp [V, hz'])
      exact (hz h).trans (hz' hzs).symm
    · filter_upwards [p.ae, m] with z hz hz'
      by_cases h : Y.thick z = 0
      · simp [V, s, h]
      · rw [hz' h, hz]
        simp [V, s, h]
  rw [(hf.split q).mean_eq]
  apply Finset.sum_eq_zero
  intro i _
  have e := h i (n i)
  rw [proj, ← Beam.flag_comp, ← hf.res_trans] at e
  rw [proj, ← Beam.flag_comp, ← hf.res_trans, e, mul_zero]

theorem occ_half (X : Shape K) :
    ∀ᵐ z ∂K.κ, F.occ (F.half X (A := A)) z = 1 / 2 * X.thick z := by
  filter_upwards [(hf.occ_into X.half_starts (⊤ : (F.slot X.half).Cut A)), hf.occ_top (X := X.half) (A := A)] with z h k
  exact h.trans k

theorem res_half (m : Y.Mask X) :
    (F.res m).cut (F.half X (A := A)) = F.half Y := by
  symm
  apply hf.eq_of_len
  · have n : Y.half.Starts X.half := by
      filter_upwards [m.starts] with z hz
      rw [Shape.thick_half, Shape.thick_half]
      gcongr
    apply (hf.into_le m.starts _ _).mp
    rw [half, ← hf.into_trans, hf.into_trans n X.half_starts]
    exact hf.into_mono _ le_top
  · rw [hf.len_eq, hf.len_eq]
    apply Y.side.mass_mono
    let w := (F.res m).cut (F.half X (A := A))
    filter_upwards [m, hf.occ_le w, hf.occ_crop m.starts (F.half X (A := A)),
      hf.occ_half X (A := A), hf.occ_half Y (A := A)] with z mz hz ec hx hy
    by_cases e : Y.thick z = 0
    · exact hz.trans (by rw [hy, e]; norm_num)
    rw [res, ec (mz e), hx, hy, mz e]

theorem res_signHalf (m : Y.Mask X) :
    (F.res m).flag (F.signHalf X (A := A)) = F.signHalf Y := by
  simp [signHalf, hf.res_half]

theorem push_half (f : Port A B) :
    (F.slot X).push f (F.half X) = F.half X := by
  rw [half, ← hf.into_push, Rack.push_top]
  rfl

theorem run_signHalf (f : Port A B) :
    (F.slot X).run f (F.signHalf X) = F.signHalf X := by
  simp [signHalf, hf.push_half]

theorem rk_half (X : Shape K) :
    rk (F.half X (A := A)) = 1 / 2 * (F.slot X).rank := by
  rcases (F.slot X).rank_spec with e | e
  · rw [(F.slot X).trivial_cut e (F.half X), Rack.rk_top, e, mul_zero]
  have hp := (hf.slot_rank X).mp e
  apply mul_left_cancel₀ hp.ne'
  rw [e, mul_one, mul_comm X.mass (1 / 2)]
  rw [← len, half, hf.len_into X.half_starts rfl, hf.len_top]
  simp [Shape.mass, Shape.half]

theorem centered_signHalf (X : Shape K) :
    F.Centered (F.signHalf X (A := A)) := by
  intro Y m
  rw [hf.res_signHalf, signHalf, Score2.toScore_addConst, Score.addConst_eq_add,
    Score.mean_add (Score2.l2 _).l1 (Score.bounded_constant _).l2.l1,
    Score2.toScore_scale, Score2.toScore_ind, Score.mean_scale _ (by norm_num),
    Score.mean_ind, hf.rk_half, Score.mean_constant, Rack.rk_top]
  ring

end SlotLaw

theorem inRange_signHalf (X : Shape K) : (F.signHalf X (A := A)).InRange (-1) 1 := by
  have h := ((Score.inRange_ind (F.half X (A := A))).scale
    (by norm_num : (0 : ℝ) ≤ 2)).addConst (-1)
  norm_num at h
  exact h

theorem pair_binary {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : Score2 L) (b : L) :
    x.pair (((Score.ind b).scale 2).addConst (-1)) =
      2 * x.pair (Score.ind b) - x.mean := by
  let y := (Score.ind b).scale 2
  rw [Score.addConst_eq_add,
    (x.realizes_fst y).pair_add (x.realizes_snd y)
      ((x.pairGrid y).realizes_constant (-1)) x.l2
      ((Score.bounded_ind b).l2.scale _) (Score.bounded_constant _).l2,
    Score.pair_scale _ _ (by norm_num), Score.pair_constant]
  ring

theorem pair_signHalf (x : (F.slot X).Flag A) :
    x.pair (F.signHalf X).toScore = 2 * x.pair (Score.ind (F.half X)) - x.mean :=
  pair_binary x _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
