module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rebate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.PairD1

/-!
# Static sorting on a family of slots

Given a board flag and many reductions, compare running a list of static
translations on the board flag with running the same translations on each
slot. A bounded static test on the result can differ; sum of absolute
differences is controlled by original board fee times test range. This is
what allows palettes in the frame method (P8).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

/-- A sorting motion, followed by a test. -/
structure Probe (S : Static) (A : Alphabet) where
  shift : List (S.Flag A)
  test : S.Flag A

class SortInput : Prop where
  contract {R : Rack} {A : Alphabet} (x y z : R.Flag A) : (x+z).d1 (y+z) ≤ x.d1 y
  bounded {R : Rack} {A : Alphabet} {x y : R.Flag A} :
    x.Bounded → y.Bounded → (x+y).Bounded
  dense {R : Rack} {A : Alphabet} : Dense {x : R.Flag A | x.Bounded}
  defect {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
    {b : ∀ i, Beam X (Y i)} {w : I → ℝ} {p : Fee X} (h : p.Charges b w)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    {A : Alphabet} {x y : X.Flag A} (hx : x.Bounded) (hy : y.Bounded) :
    p.pay (x+y) + ↑((∑ i, w i * ((b i).flag (x+y)).d1 ((b i).flag x + (b i).flag y))/2 : ℝ)
      ≤ p.pay x + p.pay y

namespace Probe

open Langlands

variable {A : Alphabet} {S : Static} (X : Screen S)

def motion : List (S.Flag A) → X.Flag A → X.Flag A
  | [], x => x
  | d :: ds, x => motion ds (x + X.play d)

variable {X}

def score (P : Probe S A) (x : X.Flag A) : ℝ :=
  pairing (motion X P.shift x) (X.play P.test)

variable (X)

lemma dist_motion (ds : List (S.Flag A)) (x y : X.Flag A) :
    dist (motion X ds x) (motion X ds y) ≤ dist x y := by
  induction ds generalizing x y with
  | nil => simp [motion]
  | cons d ds ih =>
    rw [motion,motion]
    exact (ih _ _).trans (by simpa [Score2.coneAdd_eq] using dist_coneAdd_le x (X.play d) y (X.play d))

variable {X}

lemma continuous_score (P : Probe S A) : Continuous (fun x : X.Flag A => P.score x) := by
  refine Continuous.pairing ?_ continuous_const
  exact (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using dist_motion X P.shift)).continuous

lemma continuous_score_cons (P : Probe S A) (x : X.Flag A) :
    Continuous (fun d => score ⟨d::P.shift, P.test⟩ x) := by
  have : Continuous (fun d : S.Flag A => X.play d) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by
      intro d e
      rw [Screen.dist_play]
      rcases X.rank_spec with h|h <;> simp [h])).continuous
  simpa only [Function.comp_def, score, motion, Score2.coneAdd_eq] using
    (P.continuous_score (X := X)).comp ((continuous_const (y := x)).coneAdd this)

lemma score_lip [SortInput] (P : Probe S A) {K : ℝ} (hk : 0 ≤ K)
    (ht : P.test.InRange (-K) K) (x y : X.Flag A) :
    |P.score x - P.score y| ≤ K * x.d1 y := by
  obtain ⟨ds,t⟩ := P
  induction ds generalizing x y with
  | nil =>
    rw [score,score,Score2.pairing_eq,Score2.pairing_eq]
    exact Score2.abs_pair_sub_le_d1 _ _ hk (X.play_inRange ht)
  | cons d ds ih =>
    exact (ih (x + X.play d) (y + X.play d) ht).trans
      (mul_le_mul_of_nonneg_left (SortInput.contract ..) hk)

variable {I : Type} [Fintype I] {Y : I → Screen S}
  {b : ∀ i, Beam X (Y i)} {w : I → ℝ} {p : Fee X}
  (h : p.Charges b w)
  (hp : p.total = 0)
  (hr : ∀ i (z : X.Cut A), rk ((b i).cut z) = (Y i).rank * rk z)
  {K : ℝ} (hk : 0 ≤ K)

include h hp hr hk

private lemma base (t : S.Flag A) (ht : t.InRange (-K) K) {x : X.Flag A}
    (hx : x.Bounded) {c : ℝ} (hc : p.pay x ≤ ↑c) :
    ∑ i, w i * |pairing ((b i).flag x) ((Y i).play t) - (Y i).rank * pairing x (X.play t)|
      ≤ 2*K*c := by
  obtain ⟨l,u,hl,hu⟩ := hx
  let m := max 0 (max (-l) u)
  have hm : 0 ≤ m := le_max_left ..
  have hx : x.InRange (-m) m :=
    ⟨(Score.constant_mono (neg_le.mp ((le_max_left ..).trans (le_max_right ..)))).trans hl,
     hu.trans (Score.constant_mono ((le_max_right ..).trans (le_max_right ..)))⟩
  have hy := X.play_inRange ht
  have he (i : I) : |pairing ((b i).flag x) ((Y i).play t) - (Y i).rank * pairing x (X.play t)|
      = (b i).rebate x (X.play t) := by
    have e := Beam.pair_sub_rebate_of_rk (fun _ : Unit => b i) (fun _ => 1)
      (δ := 0) (Y i).rank hm hk hx hy (by simp [hr])
    simp only [Finset.univ_unique, Finset.sum_singleton, Beam.flag_play, one_mul, mul_zero,
      zero_mul, abs_nonpos_iff] at e
    rw [Score2.pairing_eq, Score2.pairing_eq, sub_eq_iff_eq_add.mp (sub_eq_zero.mp e),
      add_sub_cancel_left, abs_of_nonneg ((b i).rebate_nonneg ..)]
  simp_rw [he]
  apply EReal.coe_le_coe_iff.mp
  refine (h.rebate_le hm hk hx hy).trans ?_
  simp only [Fee.toll, Fee.pay_play, hp, mul_zero, EReal.coe_zero, add_zero]
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr (by positivity))

theorem sorted [SortInput] (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    (P : Probe S A) (ht : P.test.InRange (-K) K) {x : X.Flag A}
    (hx : x.Bounded) {c : ℝ} (hc : p.pay x ≤ ↑c) :
    ∑ i, w i * |P.score ((b i).flag x) - (Y i).rank * P.score x| ≤ 2*K*c := by
  obtain ⟨ds,t⟩ := P
  change t.InRange _ _ at ht
  induction ds generalizing x c with
  | nil => exact base h hp hr hk t ht hx hc
  | cons d ds ih =>
    let P : Probe S A := ⟨ds,t⟩
    refine SortInput.dense.induction ?_ ?_ d
    swap
    · refine isClosed_le (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Continuous.abs (Continuous.sub
          (P.continuous_score_cons _) (continuous_const.mul (P.continuous_score_cons _)))))
        continuous_const
    · intro d hd
      let y := x + X.play d
      let z i := (b i).flag x + (Y i).play d
      let f i := ((b i).flag y).d1 (z i)
      let D := ∑ i, w i * f i
      have hd' := X.play_bounded hd
      have hy : p.pay y ≤ ↑(c - D/2 : ℝ) := by
        have e := SortInput.defect h hw hm hx hd'
        simp only [Beam.flag_play, Fee.pay_play, hp, mul_zero, EReal.coe_zero, add_zero] at e
        rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
        exact e.trans hc
      rw [show 2*K*c = K*D + 2*K*(c - D/2) by ring]
      refine le_trans ?_ (add_le_add le_rfl (ih (SortInput.bounded hx hd') hy))
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm K, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      refine (abs_sub_le _ (P.score ((b i).flag y)) _).trans (add_le_add ?_ le_rfl)
      rw [abs_sub_comm]
      exact P.score_lip hk ht _ (z i)

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
