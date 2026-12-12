module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteGates
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PairingNormalization
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PointwiseDrift

/-!
# Site-varying drift

Cf. MetricFlow, ListBounds, Staves, SpotPulse and PowderFall.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

open Presentation
open scoped BigOperators Matrix.Norms.L2Operator

variable {F : ThermalInput} {n : ℕ} {i : F.ι}
variable {Q : Type} [Fintype Q] [Nonempty Q]

variable [F.MatchedTemperature]

open SpotPulse

variable [DecidableEq Q] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

public lemma slot_weight (g : Spot F n → A → ComplexGL Q) :
    drift (mail (localize g)) i ^ 2 =
      2^n * 𝔼 s, sd (pitch (block (g ⟨i,s⟩))) ^ 2 := by
  rw [← SpotPulse.weight ThermalInput.MatchedTemperature.charge (fun s => block (g ⟨i,s⟩)), spread_block F n i (fun s => g ⟨i,s⟩),
    sd_pitch_wire]
  rfl

omit [DecidableEq A] in
public lemma slot_bound {g : Spot F n → A → ComplexGL Q} {C : ℝ} (b : ∀ s a, Packed C (g s a)) :
    drift (mail (localize g)) i ≤ √(2^n) * C := by
  classical
  have := site_pos F n i
  have s (s : Spot F n) : sd (pitch (block (g s))) ≤ C := by
    rw [sd_pitch_blocks]
    exact sd_le _ fun z => abs_pitch_le (b s z.1).1 (b s z.1).2 _
  have : 0 ≤ C := (sd_nonneg _).trans (s ⟨i, Classical.ofNonempty⟩)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [slot_weight, mul_pow, Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.expect_le Finset.univ_nonempty fun _ _ => pow_le_pow_left₀ (sd_nonneg _) (s _) _

omit [F.MatchedTemperature] in
private lemma at_k (x : ℂ) : (F.k * x).re ^ 2 ≤ F.k ^ 2 * ‖x‖^2 := by
  rw [← mul_pow]
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (by simp [abs_mul]))

omit [F.MatchedTemperature] in
private lemma collect {p B : ℝ} (h : 0 ≤ B) (k : p ^ 2 ≤ 2 ^ n * (F.k ^ 2 * B)) :
    p ≤ F.unit n * (√2 * √B) := by
  have := F.unit_pos n
  apply le_of_sq_le_sq (k.trans_eq _) (by positivity)
  rw [mul_pow, mul_pow, F.unit_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt h]
  ring

omit [DecidableEq A] in
private lemma bars : SiteGateBounds F n Q A where
  area C _ b := by
    have d := fun i => slot_bound (i := i) b
    have h : Light _ := ⟨_, .of_forall d⟩
    exact ⟨h, le_of_tendsto h.tendsto (.of_forall d)⟩
  rms z w i := by
    classical
    apply collect
    · exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
    change drift (mail (localize fun s a => wave fun q => F.k * (z s a * w s q))) i ^ 2 ≤ _
    rw [slot_weight, Finset.mul_expect _ _ (F.k ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.expect_le_expect
    intro j _
    let s : Spot F n := ⟨i,j⟩
    let d a q := F.k * (z s a * w s q)
    rw [block_wave d, sd_pitch_wave, Finset.mul_expect]
    refine (sd_sq_le _).trans (Finset.expect_le_expect fun v _ => ?_)
    exact at_k _
  modulus := by
    intro
    obtain ⟨q,r,h⟩ := exists_pair_ne Q
    let w x : ℂ := if x = q then -1 else if x = r then 1 else 0
    refine ⟨w, ⟨Equiv.swap q r, ?_⟩, fun x => ?_, fun i => ?_⟩
    · intro x
      by_cases a : x = q
      · simp [a,w,h.symm]
      by_cases b : x = r
      · simp [b,w,h.symm]
      simp [w,a,b,Equiv.swap_apply_of_ne_of_ne a b]
    · unfold w; split_ifs <;> norm_num
    dsimp only
    have := site_pos F n i
    refine ⟨⟨Classical.ofNonempty, fun _ => q⟩, ⟨Classical.ofNonempty, fun _ => r⟩, ?_⟩
    rw [song_eq,bend,wave_val]
    simp [Complex.norm_exp,score,w,h.symm]
    rw [show (2:ℂ) ^ n = ((2^n:ℝ):ℂ) by push_cast; rfl, Complex.ofReal_re]
    have := F.b_pos i
    have := F.k_pos
    positivity

private lemma pitch_one (q : Q) : pitch (1 : ComplexGL Q) q = 0 := by
  rw [← abs_nonpos_iff]
  exact abs_pitch_le (by simp) (by simp) _

omit [F.MatchedTemperature] in
public lemma slot_once {X : Safe F.b.arch} {C : ℝ} (s : ∀ i, X i → Site F n i)
    (g : ∀ i, X i → ComplexGL Q) (b : ∀ i x, Packed C (g i x)) :
    Light (mail (once s g)) ∧ peak (mail (once s g)) = 0 := by
  have h : Tendsto (drift (mail (once s g))) F.b.U (𝓝 0) := by
    refine squeeze_zero (drift_nonneg _) ?_ (by simpa using F.b.t_zero.mul_const C)
    intro i
    change drift (Tube.blocks fun t x => spread F n t fun j => once s g ⟨t,x,j⟩) i ≤ _
    rw [drift_blocks]
    refine mul_le_mul_of_nonneg_left (sd_le _ ?_) (F.b.t_pos i).le
    rintro ⟨x,y⟩
    obtain ⟨e,r⟩ := spread_pitch (fun j => once s g ⟨i,x,j⟩)
    dsimp only
    rw [r, Finset.sum_eq_single (s i x)]
    · simp only [once, ↓reduceIte]
      exact abs_pitch_le (b i x).1 (b i x).2 _
    · intro j _ hj; simp [once,hj,pitch_one]
    · simp
  exact ⟨light_of_tendsto h, h.limUnder_eq⟩

private lemma parts : Parts F n Q where
  bars _ _ _ := bars
  once _ := slot_once
  rms {X} z w sym i := by
    apply collect
    · exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        Finset.expect_nonneg fun _ _ => sq_nonneg _
    let d (x : X i) s q := F.k * (z ⟨i,x,s⟩ * w ⟨i,s⟩ q)
    have zero x s : (𝔼 q, (d x s q).re) = 0 :=
      (drone_wave (d x s)).symm.trans
        ((Whole.of_prerequisites.drone Q).phase _ (sym _) _ _)
    rw [drift, mail_block]
    change (_ * sd (pitch (block fun x => spread F n i fun s => wave (d x s)))) ^ 2 ≤ _
    simp_rw [fun x => spread_wave (d x), block_wave, sd_pitch_wave, Function.uncurry, Complex.re_sum]
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (sd_sq_le _) (sq_nonneg _)) ?_
    rw [← Finset.univ_product_univ, Finset.expect_product]
    rw [Finset.mul_expect _ _ (F.k ^ 2), Finset.mul_expect _ _ (2 ^ n), Finset.mul_expect]
    apply Finset.expect_le_expect
    intro x _
    rw [second (fun s q => (d x s q).re) (zero x), SpotPulse.split ThermalInput.MatchedTemperature.charge,
      Finset.mul_expect _ _ (F.k ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.expect_le_expect
    intro j _
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun _ _ => at_k _

public theorem Stripes.of_prerequisites : Stripes := by intros _ _ _ _ _ _ _; exact parts

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
