module

public import OAI.NumberTheory.Langlands.Search.Upper.Estimates
public import OAI.NumberTheory.Langlands.Search.ScanResults.ScanApi
public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Search.Upper.Leaves
import OAI.NumberTheory.Langlands.Search.Upper.Push
import OAI.NumberTheory.Langlands.Search.Cov
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Finishing estimates

In tail controls on the slice, level errors are smaller than
`dust` by arbitrary polynomial factors. Beyond a polynomial
cutoff we can use a plain exponential moment bound instead.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper
open Filter Real MeasureTheory Score

variable {g n : ℕ}

private theorem square (g n : ℕ) {x y : ℝ} (h : x ≤ (T g n : ℝ)^2/2 + y) :
    max x 0 ^ 2 ≤ 2 * (T g n : ℝ)^4 + 2 * tailBase g n ^2 * exp (2*y) := by
  have t : y - (T g n : ℝ)^2/2 ≤ tailBase g n * exp y := by
    rw [tailBase, ← exp_add, neg_div, neg_add_eq_sub]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  have hi : max x 0 ≤ (T g n : ℝ)^2 + tailBase g n * exp y :=
    max_le (by linarith only [h,t])
      (add_nonneg (sq_nonneg _) (mul_nonneg (pos_base ..).le (exp_pos _).le))
  apply (pow_le_pow_left₀ (le_max_right ..) hi 2).trans
  rw [two_mul y, exp_add]
  linarith only [sq_nonneg ((T g n : ℝ)^2 - tailBase g n * exp y)]

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

private theorem cap_square {p : Cfg g n} {H : Score L → Score S}
    (lift : IsGLift p.Λ H) (u : S) {R} (size : R^2 ≤ p.Λ^2)
    {f} (hf : f.InRange (-R) R)
    {D e t : ℝ} (dp : 0 ≤ D) (ht : t^2 = 1)
    {bad : Set ℝ} (meas : MeasurableSet bad)
    (rare : ((H f).slice (bot_le : ⊥ ≤ u)).law.real bad ≤ e)
    (x : ℝ → ℝ) (good : ∀ y ∉ bad, x y ≤ D)
    (all : ∀ y, x y ≤ (T g n : ℝ)^2/2 + t*y) :
    (∫ y, max (x y) 0 ^ 2 ∂((H f).slice (bot_le : ⊥ ≤ u)).law) ≤
      D^2 * rk u + (2 * (T g n : ℝ)^4 * e + 2 * exp 2 * tailBase g n ^2) := by
  have cent : Centered (H f).law id :=
    ⟨measurable_id, _, (Measure.map_id).trans (lift.law hf.l2)⟩
  let μ := ((H f).slice (bot_le : ⊥ ≤ u)).law
  have total : μ.real Set.univ = rk u := by
    simp [μ, RankIcc.rk_eq]
  let Y y := exp (2*t*y)
  have iY : Integrable Y (H f).law := cent.integrable_exp_mul _
  have dom : μ ≤ (H f).law := (H f).law_slice_le _
  have bill : (∫ y, Y y ∂μ) ≤ exp 2 := by
    apply (integral_mono_measure dom (.of_forall (fun y => (exp_pos _).le)) iY).trans
    refine (cent.mgf_eq (2*t)).trans_le (exp_le_exp.mpr ?_)
    simp only [id_eq, ← sq, mul_pow, ht]
    rw [← Score.pair_self_eq_integral, lift.pair hf.l2 hf.l2]
    have h : f.pair f / (den L * p.Λ ^ 2) ≤ 1 :=
      (div_le_one (mul_pos lift.den_pos (sq_pos_of_pos lift.pos))).mpr
        ((ranged_sq hf).trans (mul_le_mul_of_nonneg_left size lift.den_pos.le))
    linarith only [h]
  let A := 2 * (T g n : ℝ)^4
  let B := 2 * tailBase g n ^2
  have ix : Integrable (bad.indicator (fun _ => A)) μ := (integrable_const _).indicator meas
  have iy : Integrable (fun y => B * Y y) μ := (iY.mono_measure dom).const_mul B
  have ixy : Integrable (fun y => bad.indicator (fun _ => A) y + B * Y y) μ := ix.add iy
  calc
    _ ≤ ∫ y, D^2 + (bad.indicator (fun _ => A) y + B * Y y) ∂μ := by
      apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
        ((integrable_const _).add (ix.add iy))
      refine .of_forall fun y => ?_
      change _ ≤ _ + (_ + B * exp (2*t*y))
      by_cases h : y ∈ bad
      · rw [Set.indicator_of_mem h, mul_assoc 2 t]
        exact (square g n (all y)).trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [Set.indicator_of_notMem h, zero_add]
        exact (pow_le_pow_left₀ (le_max_right ..) (max_le (good y h) dp) 2).trans
          (le_add_of_nonneg_right (by unfold B; positivity))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) ixy, integral_add ix iy,
        integral_const, total, smul_eq_mul, mul_comm (rk u),
        integral_indicator meas, setIntegral_const, smul_eq_mul, mul_comm _ A,
        integral_const_mul, mul_right_comm 2 (exp 2)]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left rare (by unfold A; positivity))
        (mul_le_mul_of_nonneg_left bill (by unfold B; positivity)))

private theorem zone_view [LiftResults] {p : Cfg g n} {H : Score L → Score S} {u : S}
    (lift : IsGLift p.Λ H) {a b R δ d e : ℝ}
    (Z : Zone R H u d e)
    (aR : |a| ≤ R) (bR : |b| ≤ R) (size : R^2 ≤ p.Λ^2)
    (ample : R ≤ (T g n : ℝ)^2/2) (slack : d ≤ δ) (sq : (3*d)^2 ≤ δ)
    (tiny : e ≤ dust g n)
    (cheap : 2 * (T g n : ℝ)^4 * (2*e) + 2 * exp 2 * tailBase g n ^2 ≤ dust g n) :
    RegionView g n δ a b H u := by
  rcases abs_le.mp aR with ⟨al,au⟩
  rcases abs_le.mp bR with ⟨bl,bu⟩
  have endgame := add_le_add (mul_le_mul_of_nonneg_right sq (rk_nonneg u)) cheap
  have dp := Z.d_pos
  have hit (f : Score S) (t : ℝ) :
      (f.slice (bot_le : ⊥ ≤ u)).law.real (Set.Ici t) = rk (u ⊓ f.ge t) := by
    simp [RankIcc.rk_eq,RankIcc.cut,inf_comm]
  constructor
  · intro f k hf hk split h t
    exact (gap_anti_right (ge_antitone _ (sub_le_sub_left slack _)) _).trans
      ((Z.order (hf.mono al bu) (hk.mono al bu) split h t).trans tiny)
  · intro f hf
    exact (gap_anti_right (ge_antitone _ (sub_le_sub_left slack _)) _).trans
      ((Z.low (hf.mono al bu) hf.1).trans tiny)
  · intro f hf
    apply le_trans _ endgame
    refine cap_square lift u size (hf.mono al bu) (by positivity)
      (by norm_num : (-1:ℝ)^2 = 1) (bad := (Set.Ici (a-d))ᶜ)
      measurableSet_Ici.compl ?_ _ ?_ ?_
    · rw [measureReal_compl measurableSet_Ici, hit]
      simpa [RankIcc.rk_eq, gap] using
        (Z.low (hf.mono al bu) hf.1).trans (show e ≤ 2*e by linarith only [Z.nn])
    · intro y h
      have : a-d ≤ y := not_not.mp h
      linarith only [this,dp]
    · intro y
      linarith only [au,ample]
  · intro f hf split
    apply le_trans _ endgame
    refine cap_square lift u size (hf.mono al bu) (by positivity)
      (by norm_num : (1:ℝ)^2 = 1) (bad := Set.Ici (b+3*d))
      measurableSet_Ici ?_ _ ?_ ?_
    · rw [hit]
      exact Z.high lift (hf.mono al bu) split bl bu hf.2
    · intro y h
      have : y < b+3*d := not_le.mp h
      linarith only [this]
    · intro y
      linarith only [bl,ample]

private def repeats (g n : ℕ) (c : ℝ) := (T g n : ℝ) * (2*c + 1) + 2

private theorem afford_tails {I : Type} (d : Setup I) :
    ∀ᶠ w in d.W.f, ∀ i,
      let n := d.n w.2
      toll d.g n i ≤ dust d.g n ∧
      2 * (T d.g n : ℝ)^4 * (2*toll d.g n i) +
        2 * exp 2 * tailBase d.g n ^2 ≤ dust d.g n := by
  refine allDepth d (P := fun w c _ =>
    let n := d.n w.2
    let t := repeats d.g n c * burr d.g n
    t ≤ dust d.g n ∧
      2 * (T d.g n : ℝ)^4 * (2*t) + 2 * exp 2 * tailBase d.g n ^2 ≤ dust d.g n)
    fun i => ?_
  have rep := (d.degT.mul ((d.degTwo.mul (degCount d i)).add d.degOne)).add d.degTwo
  filter_upwards [protect rep, protect
    (((d.degTwo.mul (d.degT.pow 4)).mul (d.degTwo.mul rep)).add
      (d.degTwo.mul (d.degConst (exp_pos 2)))), base_sq_le_burr d] with w tot tail bulk
  rw [add_mul, mul_assoc, mul_assoc 2 _ (burr ..)] at tail
  refine ⟨tot, le_trans ?_ tail⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bulk (by positivity))

public theorem estimates [LiftResults] [ScanResults] : Estimates where
  sharp d := sharp d
  band d := price_band d
  clear := clear
  region {I} d z a b {δ} hp := by
    obtain ⟨R,aR,bR,rp⟩ : ∃ R, |a| ≤ R ∧ |b| ≤ R ∧ 1 ≤ R :=
      ⟨max |a| (max |b| 1), le_max_left .., le_max_of_le_right (le_max_left ..),
        le_max_of_le_right (le_max_right ..)⟩
    have degR := d.degConst (zero_lt_one.trans_le rp)
    have degD := (d.degConst (by linarith : 0 < 4*R+2)).mul (degTol d)
    filter_upwards [
      zone d z rp, afford_tails d,
      (degR.pow 2).le (d.degΛ.pow 2) (by push_cast; linarith),
      degR.le ((d.degT.pow 2).div d.degTwo) (by push_cast; linarith),
      degD.le (d.degConst hp) (by norm_num),
      (((d.degConst (by norm_num : (0:ℝ)<3)).mul degD).pow 2).le (d.degConst hp) (by norm_num)]
      with w zone tails size ample slack sq
    intro _ _ _ _ _ _ _ _ H lift i x ok
    exact zone_view lift (zone H lift i x ok) aR bR size ample slack sq (tails i).1 (tails i).2

end OAI.NumberTheory.Langlands.Search.Upper
