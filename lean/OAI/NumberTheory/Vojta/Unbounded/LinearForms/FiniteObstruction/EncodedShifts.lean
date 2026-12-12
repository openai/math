module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.TwoStageTransport
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Synchronization
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Scales
import OAI.NumberTheory.ABC.Assembly.Estimates
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.ExpansionMain

/-!
# Reachability for encoded shifts

We fix the matrix size and block shape given by central transport, and
for all sufficiently large master scales S use a `Pair` of explicit
mask scales. We serve the first stage by WJ box expansion; this is
possible since we use full unitriangular groups just like WJ. The
second stage is served by central transport when the shifts to be
transported are encoded. It's crucial that the coefficient C from
central transport is fixed before the digit parameter.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket Filter Real
open Central (box)
open OAI.NumberTheory.ABC.Transport (boxTheorems)

variable {s r : ℕ} [NeZero s]

private theorem fee_budget (z : ℝ) (hz : 0 < z) {X Y C : ℝ} (hY : 0 ≤ Y) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, ∀ H : ℝ, 1 ≤ H / k →
      q * C * (3 * (H / k) + H / k) + q * Y * exp X ≤ z * q * H := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4 * C + Y * exp X) / z))] with k hk ratio q H h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ q * C * (3 * (H / k) + H / k) + q * Y * exp X * (H / k) := by
      gcongr 1
      exact le_mul_of_one_le_right (by positivity) h
    _ = q * (4 * C + Y * exp X) * (H / k) := by ring
    _ ≤ q * (k * z) * (H / k) := by
      gcongr
      exact (div_le_iff₀ hz).mp ratio
    _ = z * q * H := by field_simp

private theorem expand {σ : Scale} {d : ℕ} (hd : 10 ^ 6 ≤ d)
    (shape : Shape d s) {X Y : ℝ} (p : Pair d σ.S X Y)
    (K : Type) [Field K] [NumberField K] :
    Served shape σ.a (box (𝓞 K) d X) (box _ d Y)
      (fun q => q * Y * exp X) (exp (-σ.lam * σ.B)) := by
  obtain ⟨j, grid⟩ := p.grid
  obtain ⟨e, go⟩ := Transport.Expansion.proved hd σ.a_pos σ.a_le p.d_le σ.inv_a.le
    p.thresholdX j grid
  refine ⟨e, ?_⟩
  filter_upwards [go] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P.onInt hp.onInt
  exact ⟨D, le, (AlgebraicTransport.Shuttle.of_int K (𝓞 K) sh).mono le_rfl p.leakageX⟩

/-- Encoded shifts of cost ≤ H/k (and additive size input 3H/k) are
reachable when k is large enough (s,r fixed and S sufficiently large). -/
public theorem reach (shift : Central.ShiftBound) (hs : 10 ^ 6 ≤ s) (hr : 0 < r) :
    ∃ d : ℕ, ∃ shape : Shape d s, ∃ _ : NeZero d,
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ σ : Scale, σ.S = S → d ≤ σ.S ∧
          ∀ (K : Type) [Field K] [NumberField K]
            (H : Fin σ.N → ℝ) (y : Fin σ.N → Fin σ.n → 𝓞 K),
            (∀ i, 1 ≤ H i / k) →
            (∀ i j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k)) →
            Connected σ H y shape := by
  obtain ⟨d, hd, shape, translate⟩ := shift s r hs hr
  have : NeZero d := ⟨by omega⟩
  have hd' : 1000 ≤ d := by omega
  refine ⟨d, shape, inferInstance, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (64 * d : ℝ)]
    with S hS plenty
  -- The channel count isn't chosen yet; the settings here only use S.
  let σ₀ : Scale := ⟨S, hS, 1, le_rfl⟩
  obtain ⟨X, Y, p⟩ := exists_pair (NeZero.pos d) plenty
  obtain ⟨C, _, shift⟩ := translate σ₀.a_pos σ₀.a_le p.d_le σ₀.inv_a.le p.thresholdY
  filter_upwards [fee_budget (X := X) (C := C) (σ₀.zeta * σ₀.gamma / 4)
    (div_pos (mul_pos σ₀.zeta_pos σ₀.gamma_pos) (by norm_num)) p.Y_nonneg] with k hk
  intro σ hσ
  subst S
  refine ⟨p.inScale, ?_⟩
  intro K _ _ H y hH hy
  apply connect (feeHub := fun i q => q * C * (3 * (H i / k) + H i / k))
    (expand (hs.trans hd) shape p K)
  · intro i j
    obtain ⟨e, he⟩ := shift (mul_nonneg (by norm_num) (zero_le_one.trans (hH i))) (hH i) (hy i j)
    refine ⟨e, ?_⟩
    filter_upwards [he] with q hq P hp
    obtain ⟨D, le, sh⟩ := hq P hp
    exact ⟨D, le, sh.mono le_rfl p.leakageY⟩
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdX)).trans p.budgetX
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdY)).trans p.budgetY
  · exact fun i q => hk q _ (hH i)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
