module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.EndpointBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkings
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkingTower
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.HeightBudget

/-!
# Compatible archimedean and p-adic specializations

The two families of torus evaluations use compatible lifts of packet
markings. The admissible evaluations satisfy the same local endpoint bounds
at both types of place.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice UltrametricAbsoluteValue Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

public structure MarkedCover (A : Preset B) (s : MeasurementStage (P.job d)) (u : LocalPriceExtension p) where
  easy : ComplexPoints.AvoidsSmallExceptions s.f
  mark (m : ℕ) : Marks A m (s.rootsOfUnityOrder L m)
  towers : ∀ᶠ m in D.U, Towers (mark m)
  screen : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w
  charge (α : (P.job d).P) : MetricComparison.PairedEvaluations u screen
  paid (α i b) : (charge α).lamp.σ i b ∈ P.bag (s.f.n i) (P.digit (s.f.n i) α)
  shifted (α i b) : let S := (charge α).shot true i b
    S.y = S.σ ((mark (s.f.n i)).r .t)
  arch : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
    Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (screen.shot i b) s.s
  loc (α) : ∀ᶠ i in s.f.V, ∀ b a,
    Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) ((charge α).shot a i b) s.s

variable [Fact L.Prime]

private def schedule (s : MeasurementStage (P.job d)) : ℕ → ℕ → MetricComparison.Key → ℝ :=
  MetricComparison.Key.radii _ s.w (fun m _ => -(D.clock.k m ^ s.s) / s.rootsOfUnityOrder L m)
    (fun m _ => Real.log ‖t‖ * D.clock.k m ^ D.clock.a / s.rootsOfUnityOrder L m)

omit [HasFullValueGroup] in
public lemma stage_budget (A : Preset B) (s : MeasurementStage (P.job d)) :
    ∃ R : ℕ → Places.Place → ℝ, D.clock.Sub (fun m => (P.μ m).toLaw.mean (R m)) ∧
      ∀ᶠ m in D.U, Places.Light (R m) ∧ ∀ v, Envelope A m (s.rootsOfUnityOrder L m) v (R m v) (R m v) :=
  A.budget _ (s.rootsOfUnityOrder_growth L).log_sub

variable {f : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w}

omit [HasFullValueGroup] in
private lemma arch_ready (A : Preset B) (easy : ComplexPoints.AvoidsSmallExceptions s.f) (hr : f.r = schedule s) :
    ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (f.shot i b) s.s := by
  obtain ⟨R, hmean, hR⟩ := stage_budget A s
  let δ := D.clock.a / 10000
  have hp : 0 < δ := div_pos D.clock.a_pos (by norm_num)
  have le := ((D.clock.kpow_rate (δ/2)).mul_sub ((D.clock.sub_const 1).add hmean)).le
    (half_lt_self hp)
  filter_upwards [easy.actual R
      (hR.mono (fun _ h => ⟨h.1, fun v => (h.2 v).nonneg⟩)) _ (half_pos hp),
      s.f.eventually le, s.f.eventually hR, s.f.eventually
        (margin n s.s_mem (neg_pos.mpr B.tlog_neg))]
    with i hcost hle hr' mar
  filter_upwards [hcost ()] with b hb
  have av : (f.shot i b).v.a = 1 := rfl
  have scale_eq_one : (f.shot i b).h (D.clock.k (s.f.n i)) D.clock.a = 1 := by simp [Shot.h, av]
  have rad := f.radius i b
  rw [hr] at rad
  refine ⟨mar, .inl (fun _ => rfl), ?_, ?_, ?_⟩
  · rw [av, one_mul]
    exact (hr'.2 _).mono (hb.trans hle) (hb.trans hle) le_rfl
  · rw [scale_eq_one, div_one]
    exact rad .u
  · rw [scale_eq_one, div_one]
    exact rad .t

private lemma loc_ready (A : Preset B) (hne : L ≠ p)
    (hr : f.r = schedule s) (c : MetricComparison.PairedEvaluations u f) (α : (P.job d).P)
    (paid : ∀ i b, c.lamp.σ i b ∈ P.bag (s.f.n i) (P.digit (s.f.n i) α)) :
    ∀ᶠ i in s.f.V, ∀ b a, Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (c.shot a i b) s.s := by
  filter_upwards [s.f.eventually A.envelope_loc,
      s.f.eventually (margin n s.s_mem (neg_pos.mpr B.tlog_neg))]
    with i env mar b a
  have av : (c.shot a i b).v.a = 0 := rfl
  have cop : Nat.Coprime p (s.rootsOfUnityOrder L (s.f.n i)) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hne.symm).pow_right _
  have rad := c.radius_point a i b
  rw [CalibrationProblem.plan_h, hr] at rad
  refine ⟨mar, .inr ⟨LocalWeights.valuationPlace.nonarch, ?_⟩, ?_, ?_, ?_⟩
  · rw [← map_natCast (c.shot a i b).σ, Shot.map_abv]
    exact ProductFormula.padicPlace_coprime _ cop
  · rw [av, zero_mul]
    exact env _ _ (paid i b) _ cop
  · rw [Shot.h, ite_eq_left av]
    exact rad .u
  · rw [Shot.h, ite_eq_left av]
    exact rad .t

private lemma radius_t {m} (M : Marks A m (s.rootsOfUnityOrder L m)) (u : LocalPriceExtension p) {σ : ProductFormula.PadicAlgEquiv p}
    (ht : σ tc = t) (b : ℕ) :
    ν (u.emb σ (M.r .t)) =
      Real.exp (schedule s m b .t / (P.job d).plan.h m) := by
  let N := s.rootsOfUnityOrder L m
  apply (pow_left_inj₀ (ν.nonneg _) (Real.exp_pos _).le (NeZero.ne N)).mp
  rw [← map_pow, ← map_pow, M.r_pow, u.norm_emb, Preset.raw, ht,
    ← Real.exp_nat_mul, CalibrationProblem.plan_h]
  change ‖t‖ = Real.exp (N * (Real.log ‖t‖ * (D.clock.k m ^ D.clock.a) /
    N / (D.clock.k m ^ D.clock.a)))
  rw [← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    mul_div_cancel_right₀ _ (D.clock.kpow_pos ..).ne', Real.exp_log (norm_pos_iff.mpr B.t_ne)]

public lemma exists_specialization (A : Preset B) (hne : L ≠ p)
    (easy : ComplexPoints.AvoidsSmallExceptions s.f) (lights : Sampling.HasCoupledSelection u (P.job d) s.f MetricComparison.Key) :
    Nonempty (MarkedCover A s u) := by
  obtain ⟨M, towers⟩ := exists_eventually_compatible_markings A s
  obtain ⟨w, hw, hall⟩ := lights (schedule s)
  let f : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w :=
    ⟨schedule s, fun _ _ => rfl, fun _ _ => rfl, w, hw⟩
  choose lamp paid echo using hall
  let c (α : (P.job d).P) : MetricComparison.PairedEvaluations u f := {
    lamp := lamp α
    echo := echo α
    y := fun i b => Units.mk0 ((lamp α).π i b ((M (s.f.n i)).r .t))
      ((map_ne_zero _).mpr ((M (s.f.n i)).r_ne .t))
    radius := fun i b => radius_t (s := s) _ _ (paid α i b).1 b }
  exact ⟨⟨easy, M, towers, f, c, paid, fun _ _ _ => rfl,
    arch_ready A easy rfl, fun α => loc_ready A hne rfl (c α) α (paid α)⟩⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
