module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.BillMeans
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel

/-! Scale-covariant price bill. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

set_option autoImplicit false
open Entangle
open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
variable {c : Chart L ι} {n : ℕ} {F : FlagChain L n}


lemma residue_nonneg (h : c.Good F) {X} (hx : X ∈ tests ι) :
    0 ≤ (c.gW F X).toReal - c.g F X X :=
  (h.usable hx).rest_nonneg

lemma bill_scaled [Degree.EnergyAPI.{0}]
    (h : c.Good F) {X} (hx : X ∈ tests ι) {D : Degree L}
    {Y} {r : NNReal} (hy : Y = (r:ℝ) • X) (hne : r ≠ 0)
    (on : ∀ {u}, c.reg u → D u = c.deg u Y)
    (cell : ∀ {u v} (h : u ≤ v), c.reg u → c.reg v →
      cellFuel c.reg (c.d Y) h = cellFuel D.rawP D.rawD h)
    {w} (hw : (c.gW F X).toReal - c.g F X X ≤ rk (⊤ : L) * w) :
    Bill (r⁻¹ • D) F.lo F.hi (fun i => c.θ F i X) w := by
  have hw' : (c.gW F Y).toReal - c.g F Y Y ≤ rk (⊤ : L) * ((r:ℝ)^2 * w) := by
    have hscale : (c.gW F ((r:ℝ) • X)).toReal = (r:ℝ)^2 * (c.gW F X).toReal := by
      rw [Chart.gW,Chart.d_smul]
      exact (h.usable hx).total_smul r.coe_nonneg
    rw [hy,hscale,Form.smul1,Form.smul2]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (r:ℝ))]
  subst Y
  simpa [inv_pow,inv_mul_cancel_left₀,hne] using
    (bill_at_means h ((tests_cone _).smul r.coe_nonneg hx) on cell hw').scale r⁻¹


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
