module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Afterglow
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Moonlight
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

/-!
# Aperture mass asymptotic

Here we don't even have to track the sign parity: both gross numbers are
nonnegative on the relevant ray, and differ asymptotically to leading
order by a known factor up to sign, enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate Filter _root_.Topology

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}
  {P : Site l y} {j : Jubilee P} {r : Cab M P} {a : Staff M}

open ClockData

private lemma abs_volume_signed {Leg : Type} [Fintype Leg] (c : ClockData Leg)
    (x : c.Panel → ℝ) : |c.volume (c.signed x)| = |c.volume x| := by
  simp only [volume, Finset.abs_prod]
  apply Finset.prod_congr rfl
  rintro (i | i) _
  · simp only [abs_div, abs_pow, signed_inl, abs_neg]
  · rfl

private def tariff (j : Jubilee P) (w L : ℚ) (u : ℝ) : ℝ :=
  S.clock.contactRed P.s.w (S.clock.signed (S.clock.span (span j w L u))) u

variable {w L : ℚ}

private lemma tariff_cont (hp : P.Good) : Continuous (tariff j w L) := by
  have h : Continuous (span j w L) :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  refine continuous_iff_continuousAt.mpr fun u =>
    S.clock.tendsto_contactRed tendsto_const_nhds ?_ tendsto_id
      (fun i => (hp.sane.native.pos i).ne')
  have z := tendsto_pi_nhds.mp (h.tendsto u)
  refine tendsto_pi_nhds.mpr ?_
  rintro (i|i)
  · exact ((z _).add (z _)).neg
  · exact (z _).sub (z _)

private lemma at_zero (hp : P.Good) :
    |tariff j w L 0| = S.clock.kappa 0 P.s.w * |leftRate j w| := by
  have f : tariff j w L 0 =
      ((∏ i, (P.s.w i)⁻¹ ^ S.clock.dim i) / S.clock.totalDim.factorial) *
      S.clock.volume (S.clock.signed (S.clock.span (span j w L 0))) := by
    exact S.clock.contactRed_zero _ _
  have k := S.clock.kappa_pos (r:=0) hp.sane.native.pos
  calc
    _ = |S.clock.kappa 0 P.s.w * S.clock.volume
        (S.clock.signed (S.clock.span (plain j w)))| := by rw [f]; simp [span,kappa]
    _ = _ := by
      rw [abs_mul,abs_of_pos k,abs_volume_signed,leftRate,lenRR_real]
      simp

lemma lunar_area : area (j.envelope r a.z) = Worth.mass j.Ω j.Ω := by
  rw [area]
  have step : (fun t => ∑' k, (j.envelope r a.z).area t k) =
      (fun _ => Worth.mass j.Ω j.Ω) := by
    funext t
    let := Fintype.ofFinite (j.scope.R.M t)
    exact (tsum_fintype _).trans (j.scope.sum_mass t)
  rw [step]
  exact tendsto_const_nhds.limUnder_eq

variable [Teller.Deposit.BillingLaw]

theorem crescent_of (hp : P.Good) (h : j.L.Weak) (route : j.Route)
    (hon : j.e.P.Honest) (win : window j r a) (cost : Spread j r a)
    {d : Iris.Dealer S} (hc : d.Coverage) (wa : Iris.Warranty d r j.e)
    (award : Awards (j.port r a) (j.portCaller r a).fee (j.envelope r a.z)) :
    Crescent j r a := by
  intro slot paint q amt dim
  obtain ⟨L,lit,gt⟩ := ((bursts hp hc wa h paint q dim amt).and
    (eventually_gt_atTop j.L.C)).exists
  refine ⟨⟨rfl,rfl,slot⟩, award,
    L, gt, mem_of_superset self_mem_nhdsWithin (fun _ h => lit _ h), ?_⟩
  intro w hw
  obtain ⟨left,nonneg⟩ := leftRate_result hp h win hon hw
  have right (t : ℚ) (ht : 0 < t) := rightRate_result h gt ht hw route cost
  have k := S.clock.kappa_pos (r:=0) hp.sane.native.pos
  refine ⟨_, rightRate j w L, left,
    mem_of_superset self_mem_nhdsWithin (fun _ ht => (right _ ht).1), ?_⟩
  have up : Tendsto ((↑) : ℚ → ℝ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous ((↑) : ℚ → ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℚ => |tariff j w L t| / S.clock.kappa 0 P.s.w)
      (𝓝[>] 0) (𝓝 (leftRate j w)) := by
    have t := (((tariff_cont (j:=j) (w:=w) (L:=L) hp).tendsto 0).comp up).abs.div_const
      (S.clock.kappa 0 P.s.w)
    rwa [at_zero hp, abs_of_nonneg nonneg, mul_div_cancel_left₀ _ k.ne'] at t
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have rt : (0:ℝ) < t := Rat.cast_pos.mpr ht
  have p := pow_pos rt S.clock.totalDim
  have eq : rightRate j w L t = (t:ℝ)^S.clock.totalDim * tariff j w L t := rfl
  have nn := (right t ht).2
  rw [eq] at nn
  rw [abs_of_nonneg ((mul_nonneg_iff_of_pos_left p).mp nn), rate,
    amt, dim, lunar_area, eq]
  have m := j.scope.pos
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

