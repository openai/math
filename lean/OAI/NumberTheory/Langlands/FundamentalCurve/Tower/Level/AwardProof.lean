module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tempo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cadence
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Valve
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Awards via variable spreads
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Schatten
attribute [local instance low] InnerProductSpace.complexToReal
open Topology

variable {f : ℕ → Profile q.G}

private lemma pulseTip (h : Profile.Narrow f 1) :
    (∀ u, Tendsto (fun n => √((lie q).pulse (f n) u)) atTop (𝓝 0)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ u, √((lie q).pulse (f n) u) ≤ K * ‖u‖ := by
  let M n := (f n).mass⁻¹ • (f n).mean (lie q).heightRep
  have m (u) : Tendsto (fun n => M n u) atTop (𝓝 u) := by
    simpa only [← Complex.ofReal_inv, Complex.coe_smul] using! h.mean (lie q).heightRep u
  have d := h.moment_div
  rw [TimeGroup.scale_one] at d
  constructor
  · intro u
    have t := (((d.const_mul (‖u‖^2)).add_const (‖u‖^2)).sub
      (((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) (m u)).const_mul 2)).sqrt
    rw [real_inner_self_eq_norm_sq,mul_one,two_mul,sub_self,Real.sqrt_zero] at t
    exact t
  obtain ⟨C,b⟩ := banach_steinhaus (g := M) fun u => by
    obtain ⟨c,g⟩ := (m u).norm.bddAbove_range
    exact ⟨c, fun n => g ⟨n,rfl⟩⟩
  have c := (norm_nonneg _).trans (b 0)
  refine ⟨√(3 + 2 * C), by positivity, ?_⟩
  filter_upwards [d.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n dn
  intro u
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change _ + _ - 2 * ⟪u,M n u⟫_ℝ ≤ _
  have g : -⟪u,M n u⟫_ℝ ≤ ‖u‖ * (C * ‖u‖) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((M n).le_of_opNorm_le (b n) _) (norm_nonneg _)))
  linarith only [g,mul_le_mul_of_nonneg_left dn (sq_nonneg ‖u‖)]

variable [HaveMotionSpectrum] [ModesTheory.{0}] [SetupPricesAPI]

public theorem awards (T : Tower B) [T.Valid] [Metronome T] : Awards T where
  earn {q r t l} s {f} h {g} hg {τ} pay {δ} d := by
    obtain ⟨S,p⟩ := Metronome.plays s
    obtain ⟨lim,K,k,b⟩ := pulseTip h.toNarrow
    filter_upwards [variable_spread p.dense τ _ lim k b (half_pos d),
      h.cost.eventually (ge_mem_nhds (half_pos d))] with n vn cn
    have m := h.pos n
    have bpos := half_pos (mul_pos d m)
    obtain ⟨ι,_,u,v,z,de,a⟩ := vn _
      (lt_min (half_pos d) (Real.sqrt_pos_of_pos bpos))
    rw [lt_min_iff] at de
    rw [div_le_iff₀ m] at cn
    apply p.win (v := v) s ⟨h.ok n,(h.regular n).2⟩ m (by linarith only [cn]) hg pay z
    · linarith only [(Real.lt_sqrt (by positivity)).mp de.2]
    · exact (add_lt_add a de.1).trans_eq (add_halves _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
