module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.PaletteBounds
public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Height

/-!
# Lighting the archimedean estimates

ArithmeticOrbits comparison: windfall pays for the test tracks via ScoreVariables
(slice the gust on the original variables).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open MeasureTheory Filter Topology ExactCosts
open scoped EmbeddingLaw OAI.Analysis.Harmonic

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  (i : K →+* F) (hr : T.TestBound d N S s)

local notation "Pₛ" => Pins J C
local notation "G" => gust i hr

theorem liquid [Nonempty Q] {A : ℝ} (ha : 1 ≤ A) :
    d.R/d.k ≤ (G).bit A :=
  (div_le_div_of_nonneg_right cash_high d.k_pos.le).trans
    (by rw [TensorSeries.bit, ← mul_div_assoc];
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (G).pos.le ha) d.k_pos.le)

theorem funded_rate [Nonempty Q] {A : ℝ} (ha : 0 < A) :
    1000000*swellFactor N * (G).spend A ≤ s.rate d N S A * d.R := by
  have sf := one_le_swellFactor N
  have k := d.k_pos
  have h0 := s.delta_nonneg d.lam_pos.le d.R_pos.le (fun j => (hr.depth j).le)
  have small : 1/d.k + (G).delta ≤ allowance N * (1/d.k + s.delta d.lam d.R S) := by
    have p : 1+6*N ≤ allowance N := by linarith [trunk hr.one,hr.one]
    rw [TensorSeries.delta]
    linear_combination delta_cost hr + (1/d.k)*p +
      s.delta d.lam d.R S * one_le_allowance N
  have cash0 := (G).pos
  calc
    _ ≤ 1000000*swellFactor N * (cash d N * (A * (allowance N * _))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        small ha.le) cash0.le) (by positivity)
    _ = _ := by unfold cash GrowthBudget.rate invoice; ring

theorem song_rate [Nonempty Q] :
    d.R/d.k + 252*TensorSeries.lilt*(G).spend 1 ≤ s.rate d N S 1 * d.R := by
  refine le_trans ?_ (funded_rate i hr zero_lt_one)
  refine (add_le_add_left ((liquid i hr le_rfl).trans ((G).bit_le zero_lt_one)) _).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold TensorSeries.lilt; linarith [one_le_swellFactor N])
    ((G).spend_pos zero_lt_one).le

variable {ε : ℝ} {w : C → ℂ}

def photo (T : Test M Y Q C J K) (i : K →+* F) (e : J → ℕ+) (S : J → ℝ)
    (w : C → ℂ) {t : ℝ} (h : ℝ) (z : Palette F t J) :=
  T.fee (.tinted (z.1.1.comp i) e S z.2) w z.1.2 h

theorem focus [Nonempty Q] (hw : T.Scored .arch d.lam ε w)
    (z : Slip F none d.lam) (h : ℝ) (θ : Pₛ → Circle) :
    |photo T i e S w h (z, θ ∘ Sum.inl) - (G).air z h (span T d N S) θ| ≤ ε := by
  have y : Curl T d N 1 0 (slack T d N) := by
    rw [← matched_one (slack T d N)]; exact curl_exact
  exact (fee_gap i hr .air z.1 z.2 zero_lt_one (one_mul _).symm hw y
    (air_edge (span T d N S) θ)).trans (add_zero _).le

theorem cover [Nonempty Q] (hw : T.Scored .arch d.lam 0 w)
    (z : Slip F none d.lam)
    (hk : T.Deck e S w (z.1.comp i) z.2) (h : ℝ) :
    (G).Shell z h (span T d N S) (teeth e) := by
  have e' θ := sub_eq_zero.mp (abs_nonpos_iff.mp (focus i hr hw z h θ))
  intro θ ψ he
  rw [← e',← e']
  exact congrFun (hk (θ ∘ Sum.inl) _ (fun j => he (.inl j))) _

omit [Nonempty C] in
private theorem crop :
    MeasurePreserving (fun θ => θ ∘ Sum.inl) (hue Pₛ) (hue J) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi (fun _ : Pₛ => OAI.Analysis.Harmonic.circleMeasure))

attribute [local instance] archProb

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
  {V : Set RPlace} (r : Roof F V)

include hr

theorem arch [TensorSeries.Breeze] : T.ArchEstimate i d N S s r := by
  intro w hw m hm good deck
  cases isEmpty_or_nonempty Q with
  | inl =>
    unfold Test.picture
    simp only [vol_zero, Test.target_empty]
    exact Tracks.zero_obs _ (mul_nonneg (s.rate_nonneg (fun j => (hr.depth j).le)
      zero_le_one) d.R_pos.le)
  | inr =>
    have cost := (G).melody r hm (fun z hz => favorable hr (good z hz)) (by
      rcases deck with roots|⟨w₀,hf,k⟩
      · left
        rintro (j|c)
        · exact roots j
        · exact ⟨1,IsPrimitiveRoot.one⟩
      · exact Or.inr fun z hz => cover i hr hf z (k z hz))
    rw [← target i hr]
    refine Tracks.by_payment (measurable_fst hm)
      ((T.measurable_picture i e S w hw.nonzero).indicator (measurable_fst hm))
      ((MeasurePreserving.id _).prod (crop (C := C)))
      (u := photo T i e S w) (fun z _ => T.tends_arch _ _ _ hw.nonzero) ?_
    filter_upwards [cost] with h pay
    refine ⟨_,((Fund.const (div_pos d.R_pos d.k_pos).le).add pay).raise (song_rate i hr),
      Eventually.of_forall fun z hz => ?_⟩
    rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' m from hz)]
    exact (abs_sub_le _ _ _).trans (add_le_add (focus i hr hw z.1 h z.2) le_rfl)

theorem lantern [TensorSeries.Breeze] : T.Lit i d N S s r :=
  ⟨floats i hr r, arch i hr r, special i hr r⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

namespace OAI.NumberTheory.Transcendence.VolumeComparison

theorem MeanEstimate.of_prerequisites [TensorSeries.Breeze] : MeanEstimate where
  lit hr _ _ _ _ i _ r := ScoreVariables.lantern i hr.freeboard r

end OAI.NumberTheory.Transcendence.VolumeComparison
