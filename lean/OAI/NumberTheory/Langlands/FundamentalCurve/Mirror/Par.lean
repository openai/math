module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mixture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Aerial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayScale
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayFlat

/-! Probe degrees in par (n-normalized) units. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped NNReal Ac
open ED Code Torsion
set_option autoImplicit false

def gain (k : ℤ) : ℝ≥0 := ⟨(k:ℝ)^2,sq_nonneg _⟩

lemma gain_ne (k : ℤ) [NeZero k] : gain k ≠ 0 :=
  NNReal.coe_ne_zero.mp (pow_ne_zero _ (by exact_mod_cast NeZero.ne k))

namespace Mosaic

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Space C]
variable {L : Type} [AddCommGroup L] {X Y : C} (a : Mosaic L X)

def par (n : ℤ) (x : L) := (gain n)⁻¹ • a.degree x

variable {a}
lemma Mixes.duet [Tensor C] [TensorMeasured C] [Degree.EnergyAPI.{0}]
    [SwayLaw] [MixtureLaw] {b : Mosaic L Y} {c : Mosaic L (X ⊗ₒ Y)}
    (h : a.Mixes b c) (n : ℤ) [NeZero n] (x) :
    Duet (Sb.pair X Y) (a.par n x) (b.par n x) (c.par n x) :=
  (Duet.reverse (MixtureLaw.reverse h x)).scale (inv_ne_zero (gain_ne n))

variable [PhaseLaws] [TorsionLaws] [Random.API]


variable (a) in
lemma par_scale (n m k : ℤ) [NeZero k] (x : L) [NeZero n] :
    a.par m (k • x) = ((gain m)⁻¹ * gain k * gain n) • a.par n x := by
  rw [par,par,← mul_smul,mul_inv_cancel_right₀ (gain_ne n),mul_smul]
  congr 1
  ext z
  rw [degree_scale,Degree.smul_apply]
  rfl

namespace Isotope

variable (h : a.Isotope)
include h

lemma par_top (n : ℤ) (x) : a.par n x ⊤ = 0 := by
  simp [par,a.degree_top,total,h _ _]

lemma par_le (n : ℤ) (x B) : a.par n x B ≤ 0 := by
  have le : a.degree x B ≤ 0 := by
    simpa using a.upper x 0 B (by simp [q,h _ _])
  rw [par,Degree.smul_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (by simp) le

lemma sway [Degree.EnergyAPI.{0}] (n : ℤ) (x) :
    Sway (a.par n x) ⊥ ⊤ 0 (len C X) 0 0 := by
  rw [← Sb.rk_top]
  exact (RMS.flat (by rw [h.par_top,zero_mul,EReal.coe_zero])
    (fun z => by rw [zero_mul,EReal.coe_zero]; exact h.par_le ..)).sway

lemma descended {n : ℤ} [NeZero n] {x} {R}
    (hr : (a.ribbon x).Rollback R n) (s : R.OpenSky) :
    R.deg = a.par n x := by
  have he : a.degree x = gain n • R.deg := by
    ext z
    exact Ribbon.Covered.degree (fun _ _ _ f => (hr.mp f).1)
      s.toAir.full (by simpa [total,h _ _] using a.full x) z
  rw [par,he,← mul_smul,inv_mul_cancel₀ (gain_ne n),one_smul]

end Isotope

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
