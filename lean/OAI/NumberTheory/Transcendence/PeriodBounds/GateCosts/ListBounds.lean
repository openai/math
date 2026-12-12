module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapBounds
import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Prices on a list

Also supply drift utilities for other sections.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ComplexGL Shear Filter Topology Metric
open scoped Matrix.Norms.L2Operator BigOperators

lemma even_counts {Q : Type} [Finite Q] (w : Q → ℂ) : CuspComparison.EvenList w ↔
    ∀ v, Nat.card {q // w q = v} = Nat.card {q // w q = -v} := by
  constructor
  · rintro ⟨e,h⟩ v
    exact Nat.card_congr (e.subtypeEquiv (fun q => by simp [h]))
  intro h
  have e (v : ℂ) : Nonempty ({q // -w q = v} ≃ {q // w q = v}) :=
    Finite.card_eq.mp ((Nat.card_congr (Equiv.subtypeEquivRight (fun _ => neg_eq_iff_eq_neg))).trans
      (h v).symm)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun v => (e v).some)⟩

-- This is the pairing used internally in GatePriceControl.frequencies.
lemma pairs {Q : Type} {w : Q → ℂ} (s : CuspComparison.EvenList w) :
    ∃ e : Equiv.Perm (Q × Bit), ∀ q, w (e q).1 = duo w q := by
  obtain ⟨e,h⟩ := s
  refine ⟨GatePriceControl.turnPair e, ?_⟩
  rintro ⟨q,i⟩
  by_cases hi : i = 0 <;> simp [GatePriceControl.turnPair,duo,hi,h]

variable {A Q : Type} [Fintype A] [Fintype Q]

lemma rmsRe_le (p : A → Q → ℂ) : rmsRe p ≤ rms p := by
  unfold rmsRe rms
  apply Real.sqrt_le_sqrt
  apply Finset.expect_le_expect
  intro i _
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

variable [DecidableEq Q] [Nonempty A] [Nonempty Q]
variable (F : ThermalInput) (n : ℕ)

lemma song_eq (p : F.ι → A → Q → ℂ) : song F n p = bend (score F n p) := by
  funext i
  rw [song,mail_block,bend]
  simp_rw [spread_wave (d := fun j q => (F.k : ℂ) * p i _ q),block_wave]
  rfl

section
variable [F.MatchedTemperature]

lemma song_drift (p : F.ι → A → Q → ℂ) (i) :
    drift (song F n p) i =
      F.unit n * (√2 * sd (fun v : A × Q => (p i v.1 v.2).re)) := by
  classical
  rw [song, mail_label (fun i x => wave fun q => F.k * p i x q), drift_wire,
    drift_wind_raw_step F n ThermalInput.MatchedTemperature.charge, block_wave, sd_pitch_wave]
  simp only [Function.uncurry,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [sd_mul,abs_of_pos F.k_pos, step_cost F]
  have := F.k_pos
  field_simp

lemma song_drift_le (p : F.ι → A → Q → ℂ) (i) :
    drift (song F n p) i ≤ F.unit n * (√2 * rmsRe (p i)) := by
  have := F.unit_pos n
  rw [song_drift]
  gcongr
  exact Real.le_sqrt_of_sq_le (sd_sq_le _)

lemma song_light (p : A → Q → ℂ) : Light (song F n fun _ => p) :=
  ⟨_, .of_forall (song_drift_le F n _)⟩

lemma song_peak_le (p : A → Q → ℂ) :
    peak (song F n fun _ => p) ≤ F.unit n * (√2 * rmsRe p) :=
  le_of_tendsto ((song_light F n p).tendsto) (.of_forall (song_drift_le F n _))

end

section
variable {ι : Type} {b : ChargeScale ι} {X : Safe b.arch} {S : Safe b.arch → Type*}
  [Wires S] [∀ X, MetricSpace (S X)] [IsometricGates S]

lemma fare_adj {k g : Tube X} (hk : BoundedSurj k) (hg : BoundedSurj g)
    {x : S X} (fix : run (glide k) x = x) :
    BoundedSurj (k⁻¹ * g * k) ∧ fare x (k⁻¹ * g * k) = fare x g := by
  refine ⟨(hk.inv.mul hg).mul hk, ?_⟩
  rw [fare, glide_mul (hk.inv.mul hg) hk, glide_mul hk.inv hg,
    glide_inv hk, run_seq,run_seq,fix]
  conv_lhs => arg 2; rw [← run_inv (glide k) x,fix]
  rw [dist_run,fare]

end

section
variable [InterpolationSystem] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

local notation "Raw" => Dome F.C F.Bin

lemma cancel (w : F.ι → Q → ℂ) (s : ∀ i, CuspComparison.EvenList (w i))
    (z : F.ι → A → ℂ) (u : ℝ) (x : Raw (F.page n A)) :
    let g := song F n fun i => CuspComparison.tone (z i) (w i)
    let h := song F n fun i => CuspComparison.tone (z i) (duo (w i))
    BoundedSurj g → BoundedSurj h ∧ fare (x ⊠ quantumWire F n (Q × Bit) u) h = fare (x ⊠ quantumWire F n Q u) g := by
  choose e he using (fun i => pairs (s i))
  have p := (coolant_haar F n (Q × Bit) u).paid (x := x) (g := fun s => perm (e s.1)) (fun i => .perm _)
  dsimp only [song]
  intro hg
  rw [← fare_append hg _ _ (quantumWire F n Bit u)]
  rw [show run (F.zipG n Q Bit) (quantumWire F n Q u ⊠ quantumWire F n Bit u) =
      quantumWire F n (Q × Bit) u from F.zip_flask ..]
  suffices ∀ {a b c : Lane F n (F.page n A) → ComplexGL (Q × Bit)},
      c = a⁻¹ * b * a → mail c = (mail a)⁻¹ * mail b * mail a by
    rw [this]
    refine fare_adj p.floats (extend_mail hg).1 p.moves
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← wave_zero,wave_kron]
    rw [← mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc, perm_conj, wire_wave]
    apply congrArg wave
    funext
    simp [CuspComparison.tone,← he]
  rintro _ _ _ rfl
  rw [map_mul,map_mul,map_inv]

variable [DecidableEq A] [F.MatchedTemperature]

lemma duoModest (R : ℝ) : Modest (duoSet F n A Q R) (Low.s R / F.k) :=
  modest_inputs _ (by
    rintro _ ⟨_,_,_,h,k,t,rfl⟩
    exact ⟨_,_,_,rfl,k,h,t.keys (F.warm_page n Q),t.keys (F.warm_page n Bit)⟩)

lemma phaseGateBounds : PhaseGateBounds F n A Q where
  diagonal := song_eq F n
  phase p i := ⟨song_drift_le F n p i,rmsRe_le _⟩
  song_light p := ⟨song_light F n p,song_peak_le F n p⟩
  counts := even_counts
  pairs _ := pairs
  cancel := cancel F n
  light _ _ := GateNormBall.light
  modest := duoModest F n

end

namespace Ripple

variable {δ B : ℝ} {g : ℂ → ComplexGL Bit}

lemma near {r : ℝ} (hr : 0 < r) (hd : 0 < δ) (hB : 1 ≤ B) :
    ∃ s : ℝ, 0 < s ∧ s < δ ∧ ∀ g, Ripple δ B g → ∀ z, ‖z‖ ≤ s → ‖(g z).val - 1‖ ≤ r := by
  obtain ⟨d, dp, df, dr⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ B * d / (1-d) ≤ r := by
    have k : ContinuousAt (fun d => B * d / (1 - d)) 0 := by fun_prop (disch := simp)
    exact (eventually_mem_nhdsWithin.and (((gt_mem_nhds zero_lt_one).and
      (k.eventually (ge_mem_nhds (by simpa)))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi _)))).exists
  have hp := half_pos hd
  have hl := half_lt_self hd
  have hs := (mul_le_of_le_one_left hp.le df.le).trans_lt hl
  refine ⟨_, mul_pos dp hp, hs, ?_⟩
  intro g h z hz
  let f y := (g y).val
  have b (j) : ‖tcoeff f 0 j‖ ≤ B / (δ/2)^j := by
    rcases h.bound with u|u
    · exact norm_tcoeff_le hp (h.holo.diffContOnCl_ball (closedBall_subset_ball hl))
        (fun _ m => u _ (sphere_subset_ball hl m)) _
    exact (u j).trans (by gcongr)
  have s : HasSum (fun j => z ^ j • tcoeff f 0 j) (f z) := by
    simpa [tcoeff] using
      hasSum_tcoeff_shift h.holo (mem_ball_zero_iff.mpr (hz.trans_lt hs)) 0
  have bd (j) : ‖z ^ j • tcoeff f 0 j‖ ≤ B * d ^ j := by
    rw [norm_smul,norm_pow]
    calc
      _ ≤ (d * (δ/2))^j * (B / (δ/2)^j) := by gcongr; exact b _
      _ = _ := by rw [mul_pow]; field_simp
  rw [norm_sub_rev]
  apply le_trans _ dr
  simpa [tcoeff,f,h.zero] using norm_sub_le_of_geometric_bound_of_hasSum df bd s 1

end Ripple

lemma enters {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ∃ T : ℝ, ∀ a k : ℝ, b ≤ a → 0 < k → T ≤ a*k →
      k * Real.exp (-a*k) ≤ Real.exp (-(a/2)*k) * s := by
  obtain ⟨t,h⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually (ge_mem_nhds (mul_pos (half_pos hb) hs)))
  refine ⟨t*2, fun a k ha hk ht => ?_⟩
  rw [show -a*k = -(a/2)*k + -(a/2*k) by ring,Real.exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (half_pos hb)
  rw [← mul_assoc]
  apply le_trans _ (h (a/2*k) (by linarith))
  rw [pow_one]
  gcongr

/-- Common strengthening for site-varying and threshold-free claims. -/
lemma quatrain (R : ℝ) {b δ B : ℝ} (hb : 0 < b) (hd : 0 < δ) (hB : 1 ≤ B) :
    ∃ r C T : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
        (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
        {l u a : ℝ} {X : Safe F.b.arch} {x : Dome F.C F.Bin X},
        |l| ≤ R → |u| ≤ R → DigitWindows l x → b ≤ a →
        (∀ (w : Spot F n → Q → ℂ), (∀ s q, ‖w s q‖ ≤ B) →
          (∀ s, CuspComparison.EvenList (w s)) →
          ∀ z : Lane F n X → ℂ, (∀ t, ‖z t‖ ≤ Real.exp (-a * F.k)) →
          Paid x (quantumWire F n Q u) (verse z w) (C * Real.exp (-r * a))) ∧
        (T ≤ a * F.k →
          F.k * Real.exp (-a * F.k) < δ ∧
          ∀ g : Spot F n → Q → ℂ → ComplexGL Bit, (∀ s q, Ripple δ B (g s q)) →
            ∀ y : Lane F n X → ℂ, (∀ t, ‖y t‖ ≤ F.k * Real.exp (-a * F.k)) →
            Paid x (quantumWire F n (Q × Bit) u) (fun t => block fun q => g (spot t) q (y t))
              (C * Real.exp (-r * a))) := by
    obtain ⟨P⟩ := Pin.exists_chart (Q := Bit)
    obtain ⟨s,ps,ls,near⟩ := Ripple.near (GatePriceControl.range_pos P) hd hB
    obtain ⟨T,ent⟩ := enters hb ps
    let c := GatePriceControl.ticket P (Low.C R) (Low.s R) B b
    let d := P.list.length * GatePriceControl.surcharge (Low.C R) (Low.s R) (b/2)
    refine ⟨Low.s R/2, max (max c d) 1,T, half_pos (Low.s_pos _),le_max_right .., ?_⟩
    intro _ _ F _ _ _ n Q _ _ _ l u a X x hl hu tap ha
    have k := quick (Q := Q) (n := n) hu hl (tap.keys (F.warm_page n Bit))
    constructor
    · intro w hw sym z hz
      exact (k.phase P hb ha w hw sym hz).enlarge (mul_le_mul_of_nonneg_right
        ((le_max_left c d).trans (le_max_left ..)) (Real.exp_pos _).le)
    intro hat
    have a1 : Real.exp (-(a/2)*F.k) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
        (half_pos (hb.trans_le ha))) F.k_pos)
    have w := ent _ _ ha F.k_pos hat
    refine ⟨(w.trans (mul_le_of_le_one_left ps.le a1.le)).trans_lt ls, ?_⟩
    intro g h y hy
    have ys j : ‖y j / (s : ℂ)‖ ≤ Real.exp (-(a/2)*F.k) := by
      rw [norm_div, Complex.norm_real,Real.norm_eq_abs, abs_of_pos ps,div_le_iff₀ ps]
      exact (hy j).trans w
    have zs (z : ℂ) (hz : z ∈ GatePriceControl.D) : ‖z * s‖ ≤ s := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ps]
      exact mul_le_of_le_one_left ps.le (mem_closedBall_zero_iff.mp hz)
    have mem (z : ℂ) hz : z * s ∈ ball (0 : ℂ) δ := mem_ball_zero_iff.mpr ((zs z hz).trans_lt ls)
    have bid := k.band P (Real.exp_pos _).le a1 (fun i q z => g i q (z*s))
      (fun i q z hz => ((h i q).holo.analyticAt (isOpen_ball.mem_nhds (mem z hz))).comp
        (f := fun z : ℂ => z * s) (analyticAt_id.mul analyticAt_const))
      (fun i q => by rw [zero_mul,(h i q).zero])
      (fun i q z hz => near _ (h i q) _ (zs z hz))
      (fun i q z hz => (h i q).det _ (mem z hz))
      ys
    have sn : (s : ℂ) ≠ 0 := by exact_mod_cast ps.ne'
    rw [show withBit (quantumWire F n Q u) (quantumWire F n Bit u) =
      quantumWire F n (Q × Bit) u from F.zip_flask ..] at bid
    simp only [div_mul_cancel₀ _ sn] at bid
    refine bid.enlarge (le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right c d).trans (le_max_left ..)) (Real.exp_pos _).le))
    unfold d
    rw [mul_assoc, show -(Low.s R/2)*a = -Low.s R*(a/2) by ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact GatePriceControl.rate_exp k.C0 F.k_pos (Low.s_pos _) (half_pos hb) (by gcongr)

theorem melodies : DiagonalGateBounds where
  phaseGateBounds := by intros; apply phaseGateBounds
  decay R {b δ} hb hd {B} hB := by
    obtain ⟨r,C,T,h,k,v⟩ := quatrain R hb hd hB
    refine ⟨r,C,T,h,k, ?_⟩
    intro _ _ F _ _ _ n Q _ _ _ l u X x hl hu tap
    constructor
    · intro a ha w hw sym
      exact (v F n Q hl hu tap ha).1 (fun s => w s.1) (fun s => hw s.1) (fun s => sym s.1)
    · intro a ha hat g hg y hy
      obtain ⟨lt,bid⟩ := (v F n Q hl hu tap ha).2 hat
      exact ⟨lt, bid (fun s => g s.1) (fun s => hg s.1) y hy⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
