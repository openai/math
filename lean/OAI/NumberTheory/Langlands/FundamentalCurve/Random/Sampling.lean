module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Saddle
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Sampling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter
open scoped NNReal RankMetric

variable {T L K : Type} [AddCommGroup T] [Infinite T]
  [CompleteLattice L] [Ranked L] [CutOK L]

namespace Instrument.Saddle

variable {I : Instrument T L K} {Y : T → L} {τ r e : ℝ} {a : L}
  (s : I.Saddle Y τ r e a)
include s

lemma mass (he : 0 ≤ e) (h) :
    |I.mass h Y - r| ≤ (e + 2 * rk (⊤ : L)) + |I.wt h - τ| * rk (⊤ : L) := by
  rw [abs_le]
  constructor
  · have b := (s.lower h).trans (s.good.mass_mono h fun x ↦ inf_le_left)
    have c : -(I.wt h - τ) * rk a ≤ |I.wt h - τ| * rk (⊤ : L) :=
      mul_le_mul (neg_le_abs _) (rk_mono le_top) (rk_nonneg _) (abs_nonneg _)
    linarith only [b, c, he, rk_nonneg (⊤ : L)]
  let k := I.center (max (I.wt h) ⌊τ⌋ + 1)
  have wk : I.wt k = max (I.wt h) ⌊τ⌋ + 1 := s.good.wt_center _
  have hh : I.wt h < I.wt k := by omega
  have hc : I.wt (I.center ⌊τ⌋) < I.wt k := by rw [s.good.wt_center]; omega
  have b := (s.good.mass_grows hh Y).trans (s.good.mass_growth hc (fun _ ↦ le_top))
  have gap : (I.wt k : ℝ) - I.wt (I.center ⌊τ⌋) ≤ 2 + |I.wt h - τ| := by
    rw [wk, s.good.wt_center]
    push_cast
    cases max_choice ((I.wt h : ℤ) : ℝ) (⌊τ⌋ : ℝ) with
    | inl h1 => rw [h1]; linarith [le_abs_self (I.wt h - τ), Int.lt_floor_add_one τ]
    | inr h1 => rw [h1]; linarith [abs_nonneg (I.wt h - τ)]
  linarith only [s.upper, b, mul_le_mul_of_nonneg_right gap (rk_nonneg (⊤ : L))]

lemma reads {W ε : ℝ} (hW : 4 ≤ W) (he : e + rk (⊤ : L) ≤ (W / 2) * ε) (h x) :
    ((I.wt h : ℝ) ≤ τ - W → gap (I.read h Y x) a ≤ ε) ∧
    (τ + W ≤ (I.wt h : ℝ) → Y x = ⊤ → gap a (I.read h Y x) ≤ ε) := by
  let k := I.center ⌊τ⌋
  have wk : I.wt k = ⌊τ⌋ := s.good.wt_center _
  have lo : (I.wt k : ℝ) ≤ τ := wk ▸ Int.floor_le τ
  have hi : τ < I.wt k + (1 : ℝ) := by rw [wk]; exact Int.lt_floor_add_one τ
  have g : (τ - I.wt k) * rk a ≤ rk (⊤ : L) :=
    (mul_le_of_le_one_left (rk_nonneg _) (by linarith)).trans (rk_mono le_top)
  let Z y := Y y ⊓ a
  have le : Z ≤ Y := fun _ ↦ inf_le_left
  have massle (z) := s.good.mass_mono z le
  have upper : I.mass k Y ≤ r + e := s.upper
  have pos : 0 < W / 2 := by linarith
  constructor
  · intro hh
    have wh : I.wt h < I.wt k := by exact_mod_cast (show (I.wt h : ℝ) < I.wt k by linarith)
    apply le_of_mul_le_mul_left _ pos
    have b := s.good.defect_growth wh Y x a
    unfold defect at b
    have factor : W / 2 ≤ (I.wt k : ℝ) - I.wt h - 1 := by linarith
    refine (mul_le_mul_of_nonneg_right factor (gap_nonneg ..)).trans ?_
    dsimp [Z] at massle
    linarith only [g, upper, he, b, s.lower k, massle h]
  · intro hh hx
    have wh : I.wt k < I.wt h := by exact_mod_cast (show (I.wt k : ℝ) < I.wt h by linarith)
    refine (gap_anti_right (s.good.read_mono h le x) _).trans ?_
    apply le_of_mul_le_mul_left _ pos
    have b := s.good.balance_growth wh (Y:=Z) (fun _ ↦ inf_le_right)
      (x:=x) (by simp [Z, hx])
    unfold balance at b
    have factor : W / 2 ≤ (I.wt h : ℝ) - I.wt k - 2 := by linarith
    refine (mul_le_mul_of_nonneg_right factor (gap_nonneg ..)).trans ?_
    have lower : r + (I.wt h - τ) * rk a ≤ I.mass h Z := s.lower h
    linarith only [g, upper, he, b, lower, massle k]

end Instrument.Saddle

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact (IsAddTorsion T)]

lemma likely_sampling (θ : ι → ℝ≥0) : Sampling θ (likely T θ) where
  map := likely_map
  injective := likely_inj
  avoids := likely_avoids
  shifts S h _ hp := likely_shifts S h hp
  mass := by
    intro L H _ _ _ I D ok F t ε he
    filter_upwards [ok.saddle θ F t ((D + tilt θ F).net_hn_ge t) (half_pos he),
      likely_atTop.eventually (grows (half_pos he) (2 * rk (⊤ : L)))] with d s large h
    refine (s.mass (by positivity) h).trans (add_le_add ?_ le_rfl)
    linarith only [large]
  reads := by
    intro L H _ _ _ I D ok F t a ha δ ε hd he
    have pos : 0 < δ * ε / 4 := by positivity
    filter_upwards [ok.saddle θ F t ha pos, likely_atTop.eventually (grows hd 4),
      likely_atTop.eventually (grows pos (rk (⊤ : L)))] with d s hW large h x
    have b := s.reads (ε:=ε) hW (by linarith only [large]) h x
    exact ⟨b.1, fun le free ↦ by simpa only [gap, inf_comm] using b.2 le (Draw.pin_free free F)⟩

