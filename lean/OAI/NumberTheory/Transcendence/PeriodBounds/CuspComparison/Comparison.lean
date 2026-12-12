module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Approximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CentralLength


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates SurfaceMetric Lamp Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

-- Slowing as in LocalEstimates.Exec.Late and credits there;
-- cf. FlagTests.Win too.
private lemma slow_song (d : ℝ → ℝ) : ∃ H, Metered d H ∧ ∀ k, 1 ≤ H k := by
  classical
  let N (k : ℝ) := Nat.findGreatest (fun n => d (n+1) ≤ k) ⌊k⌋₊
  refine ⟨fun k => (N k : ℝ)+1, ⟨?_,1,?_⟩, fun k => le_add_of_nonneg_left (by positivity)⟩
  · have G : Tendsto N atTop atTop := tendsto_atTop.2 fun n =>
      ((eventually_ge_atTop (n : ℝ)).and (eventually_ge_atTop (d (n+1)))).mono
        fun _ h => Nat.le_findGreatest (Nat.le_floor h.1) h.2
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp G)
  · filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (d ((0:ℕ)+1))] with k hk h
    field_simp
    exact Nat.findGreatest_spec (P := fun n => d (n+1) ≤ k) (Nat.zero_le _) h

private lemma good_beta [TorusGridLaws] : ∃ β : Plane ℝ, (2:ℝ) • β ∉ Set.range inc := by
  let l : Level := ⟨1,1,by decide,by decide⟩
  have := Grids.coord_gap l base 0
  exact ⟨_,(TorusGridLaws.gap_bounds _).2.mp (lt_of_lt_of_le (by norm_num [l]) this)⟩

section
variable [CuspTransport] [Triad] [TorusGridLaws] [LatticeExcursions] [ActivationFrameLaws]

public theorem HodgeEstimate.of_prerequisites : HodgeEstimate where
  songs := by
    obtain ⟨C,hC,h⟩ := CuspTransport.supply
    choose d nd cheap using fun t : ℝ => h (max t 1) (le_max_right ..)
    refine ⟨C,d,hC,nd,?_⟩
    intro t ht _ _ F _ _ _ _ l _ _ _ n hl
    have := cheap t F l n hl
    rwa [max_eq_left ht] at this
  slow := slow_song
  budget C d H hs := by
    obtain ⟨-,M,h⟩ := hs
    refine ⟨max (C + M + 1) 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
    filter_upwards [h, eventually_gt_atTop (0:ℝ)] with k g hk
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left ..) hk.le)
    rw [add_div,add_div]
    unfold score
    gcongr
  performs := by
    intro _ _ _ S f m v h s t ht L hL K hK ε hε
    have poster := (ActivationFrameLaws.lights h s).1
    obtain ⟨β,hβ⟩ := good_beta
    obtain ⟨D,nD,budget⟩ := CuspTransport.rates K hK _ (isCompact_singleton (x := β)) (by simpa using hβ)
    obtain ⟨C,F,tickets⟩ := poster.tickets K hK _ (isCompact_singleton (x := β)) L hL
    have small : ∀ᶠ k : ℝ in atTop, (D+1)^2 ≤ ε/4 * Real.log k :=
      (Real.tendsto_log_atTop.const_mul_atTop (by positivity)).eventually (eventually_ge_atTop _)
    filter_upwards [poster.showtime K hK C F 0 (ε/4) (by positivity),
      h.grows.eventually budget, h.grows.eventually (LatticeExcursions.exists_voyage K hK β),
      ht.eventually (Triad.core_exhaust hK), h.grows.eventually small] with i g gp avail core sd
    filter_upwards [g] with n on
    intro _ P gauge l ran _ _ _ e he j R hc r b J x p _ τ hτ
    -- Approximate Ψ(τ) by a classical knot center; get the tickets.
    obtain ⟨Z,g1,g2⟩ := ((tickets P l n ran _ gauge).and (gp l)).exists
    obtain ⟨V,-⟩ := avail τ hτ (l.starts b τ) Z
    have good := g1 i rfl τ hτ β rfl b e he V
    have err := ((CuspTransport.sailings _ l j).leeway p).error
      1 τ (core τ hτ) τ (one_smul ..) b (by simp) V D
    have near := (err.2 (fun _ _ => g2 τ hτ β rfl b V _ j rfl _)).2
    rw [map_one, map_one] at near
    -- Check the spectator identification.
    rw [stage]
    apply le_trans (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (shelf _ V) _) _)
    apply le_trans (add_sq_le ..)
    have last := ((on τ hτ).2 _ good).2
    let w := ε/4 * Real.log (S.fuel i).k
    apply le_trans (b := 2 * (w+w)) _ (by dsimp [w]; apply le_of_eq; ring)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
    · exact (pow_le_pow_left₀ dist_nonneg near 2).trans sd
    rw [shelf, (CuspTransport.sailings _ l j).switch.isometry.dist_eq, ← dist_run (invG e), run_inv]
    exact last

end

open StateSpace

-- First continuity as CuspComparison.Rotate.moving.
public theorem CuspApproximation.of_prerequisites [ActivationFrameLaws] [QueryActionLaws] [ActLaw] [CoreLaw]
    [Postmark] [Edge.{1}] : CuspApproximation where
  stable a τ₀ ε hε := by
    obtain ⟨_, -, hg, -⟩ := ActivationFrameLaws.frame
    let g (τ : ℍ) := scene Unit τ.toSL2R
    have det : (g τ₀).det ≠ 0 := ne_zero_of_eq_one (QueryActionLaws.standard τ₀).1
    have target : Tendsto (fun τ : ℍ => (g τ,a)) (nhds τ₀) (nhds (g τ₀,a)) :=
      (hg.tendsto τ₀).prodMk_nhds tendsto_const_nhds
    have ca := (continuousAt_act (g τ₀,a) det).tendsto.comp target
    change Tendsto (eclipse a) (nhds τ₀) (nhds (eclipse a τ₀)) at ca
    filter_upwards [Metric.tendsto_nhds.mp ca ε hε] with τ h n
    exact ((lipschitz_restrict (radial n)).dist_le_mul (eclipse a τ) (eclipse a τ₀)).trans_lt
      (by simpa using h)
  soft := by
    intro _ A _ m k toll law τ₀ d ε hε
    -- As CuspComparison.Chant.muted.
    obtain ⟨δ,hδ,cheap⟩ := law.tame Therm.unit.le d hε
    filter_upwards [Metric.tendsto_nhds.mp
      (UpperHalfPlane.continuous_coe.tendsto τ₀) (min ε δ) (lt_min hε hδ)]
      with τ g l P _
    dsimp only
    have small (x) : ‖(l.query P τ - l.query P τ₀) x‖ ≤ min ε δ := by
      simp only [Pi.sub_apply, Level.query, Z]
      rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, ← dist_eq_norm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_right dist_nonneg (Int.fract_lt_one _).le).trans g.le
    refine ⟨fun x => (small x).trans (min_le_left ..), ?_⟩
    intro σ β R b v
    have on : ∀ ζ, Lit .unit (fun _ => ()) (slips A v ζ) := by
      intro ζ s c cv w G
      apply G
      exact ⟨_, l.read b (v.knot ζ), fun _ _ _ => rfl, by
        change _ = reread A 0 1 _
        rw [reread, Arena.shift_zero, sub_zero]
        rfl⟩
    have goes (x : A l.S) (hx : Lit .unit (fun _ => ()) x) :
        m.Quiet 1 x (l.query P τ - l.query P τ₀) d ε := by
      intro Q _ w sw bw
      exact law.shine hx fun f _ => cheap f sw bw (fun i => (small i).trans (min_le_right ..))
    refine ⟨fun ζ => goes _ (on ζ), goes _ ?_⟩
    intro s c cv w G
    exact center_body (Postmark.lower v A).1 c cv w (fun ζ => on ζ _ c cv w G)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
