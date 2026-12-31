module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Orthog.Law
public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.PNT.Spectrum
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# First traces from PNT

Paper 2, orthogonality of first traces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Orthog

open Analysis.Langlands HeckeLFunctions

open URep PNT _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

variable (K ι) in
/-- First-trace estimates and local conventions for a positioned number field.
See `System.sharp`, `System.unique` for their consequences. -/
structure FirstTraces : Prop where
  choose : ∃ z : FinPlace F → ZF K ι, ∀ v, z v ∈ frobs K ι v
  regular (X : Class (ZF K ι)) : ∀ᶠ v in cofinite, X.toParam.GoodAt v
  wellDefined (X : Class (ZF K ι)) {v : FinPlace F} (hv : X.toParam.GoodAt v)
    {y z} (hy : y ∈ frobs K ι v) (hz : z ∈ frobs K ι v) :
    X.char y = X.char z
  system {z : FinPlace F → ZF K ι} (hz : ∀ v, z v ∈ frobs K ι v) : System (ideals F) z

private theorem firstTraces_of_system [PrimeDistribution K]
    (h : ∀ z : FinPlace F → ZF K ι, (∀ v, z v ∈ frobs K ι v) → System (ideals F) z) :
    FirstTraces K ι where
  choose := Classical.skolem.mp (nonempty_frobs K ι)
  regular X := X.toParam.eventually_goodAt
  wellDefined X v hv y z hy hz := by
    rw [← X.char_toParam, ← Param.sum_roots, ← Param.sum_roots, hv.roots_eq hy hz]
  system := h _

variable [PrimeDistribution K] [FullLocal K] [FullLocalBasic K]
  {z : FinPlace F → ZF K ι}

private def oscPrime (D : EulerData F) (t : ℝ) (v : FinPlace F) : ℂ :=
  primeCoeff D v * Complex.exp (Complex.I * t * (ideals F).L v)

private lemma prime_eventually (hz : ∀ v, z v ∈ frobs K ι v) (X : Class (ZF K ι)) :
    primeCoeff X.dual.euler =ᶠ[cofinite] X.char ∘ z := by
  filter_upwards [X.dual.toParam.eventually_goodAt] with v hv
  let P := Prolong.std K ι v
  rw [primeCoeff, Class.euler, Param.fullEuler_roots,
    ((Param.unramified_locFin _ P).mpr hv).eulerRoots_frob,
    ← hv.roots_inv_eq_locFin P (hz v), Param.sum_roots, Class.char_toParam,
    Class.char_dual, inv_inv]
  rfl

variable (p : TimeMode (KF K ι))

private def plain : Class (ZF K ι) := (TimeMode.irred (p.1,0)).val

omit [Stabilizers K] [PrimeDistribution K] [FullLocal K] [FullLocalBasic K] in
open scoped Classical in
private lemma plain_mult (t : ℝ) :
    (plain p).dual.timeMult t = if p.1 = 1 ∧ t = 0 then 1 else 0 := by
  erw [Class.timeMult_dual, plain, Class.timeMult_irred]
  simp

set_option backward.isDefEq.respectTransparency.types false in
private lemma osc_prime_eventually (hz : ∀ v, z v ∈ frobs K ι v) :
    oscPrime (plain p).dual.euler (-p.2) =ᶠ[cofinite] p.irred.val.char ∘ z := by
  filter_upwards [prime_eventually hz (plain p)] with v hv
  rw [oscPrime, hv, Function.comp_apply]
  change (TimeMode.irred (p.1,0)).char _ * _ = p.irred.char _
  simp_rw [TimeMode.irred_char, TimeMode.char_apply]
  simp only [neg_zero, timeChar_zero_apply, one_mul]
  rw [timeChar_apply, (hz v).1, mul_comm, ideals_L]

variable [HasSpectra K] [EulerBounds K] [OscPNT] (api : EulerData.SpectralAnalyticTheorem)

open Real
include api

omit [PrimeDistribution K] [FullLocalBasic K] in
private lemma osc_law :
    Law (ideals F) p.irred.val (oscPrime (plain p).dual.euler (-p.2)) := by
  obtain ⟨m,hm⟩ := HasSpectra.spectrum (plain p).dual
  have ht := EulerBounds.tempered (plain p).dual
  have ha := api ht hm
  have had := admissible_of_analyticLaw ht ha (fun t ht ↦ by rw [plain_mult]; simp [ht])
  obtain ⟨C,hC,h⟩ := OscPNT.law had (onLine_of_analyticLaw ha)
  have hn : 0 ≤ log (2 + |-p.2|) := Real.log_nonneg (by linarith [abs_nonneg (-p.2)])
  refine ⟨C * (1 + log (2 + |-p.2|)), by positivity, fun s hs ↦ ?_⟩
  have eq : multSum p.irred.val (pole s) = (plain p).dual.timeMult 0 * pole s (-p.2) := by
    classical
    rw [multSum_irred, plain_mult]
    by_cases hp : p.1 = 1 <;> simp [hp]
  specialize h (-p.2) (exp s) (one_le_exp hs)
  rw [log_exp, ← exp_half] at h
  rw [Size.total_Iic, eq]
  exact le_trans h (le_of_eq (by unfold rate; ring))

/-- Orthogonality input `FirstTraces` from the explicit formula and oscillatory PNT. -/
theorem from_pnt : FirstTraces K ι := by
  apply firstTraces_of_system
  intro z hz X
  induction X using Class.mode_induction with
  | zero => rw [Class.char_zero]; exact Law.zero
  | add X Y hx hy => rw [Class.char_add]; exact hx.add hy
  | mode m => exact (osc_law m api).congr (osc_prime_eventually m hz)

end OAI.NumberTheory.Langlands.FundamentalCurve.Orthog
