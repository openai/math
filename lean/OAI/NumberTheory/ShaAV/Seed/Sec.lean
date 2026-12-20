module

public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaFiniteness.Adelic.Sections

@[expose] public section
noncomputable section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

variable (X : AV)

/-- Convert a function representing a section to geometric coordinates. -/
def geo (n l : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  X.normer n x ^ l * f x

def geoLM (n l : ℕ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  LinearMap.mulLeft ℂ (fun x => X.normer n x ^ l)

lemma geoLM_apply (n l : ℕ) (f : X → ℂ) : X.geoLM n l f = X.geo n l f := rfl

/-- Sections are forms after conversion. -/
def sec (n l : ℕ) : Submodule ℂ (X → ℂ) :=
  (X.forms (n ^ 2 * l)).comap (X.geoLM n l)

lemma mem_sec {n l : ℕ} {f : X → ℂ} :
    f ∈ X.sec n l ↔ X.geo n l f ∈ X.forms (n ^ 2 * l) := .rfl

/-- Metric weight for sections. -/
def meter (n l : ℕ) (w : World) (x : X) : ℝ :=
  X.weight w (n • x) ^ l

/-- Pointwise norm of the section at a place and point. -/
def fee (n l : ℕ) (w : World) (f : X → ℂ) (x : X) : ℝ :=
  w.v (f x) * X.meter n l w x

/-- A small K-rational section with archimedean budget B. -/
structure SmallSec (n l : ℕ) (act : AutC → X → X) (K : Amb) (B : ℝ) (f : X → ℂ) : Prop where
  mem : f ∈ X.sec n l
  cov : Covariant act K f
  bound : ∀ w x, X.fee n l w f x ≤ exp (winf B w)

@[simp] lemma meter_one (l : ℕ) (w : World) (x : X) :
    X.meter 1 l w x = X.weight w x ^ l := by
  rw [meter, one_smul]

variable [X.Standard]

@[simp] lemma geo_one (l : ℕ) (f : X → ℂ) : X.geo 1 l f = f := by
  funext x
  have h : X.normer 1 x = X.normer 1 x * X.normer 1 x := by
    simpa only [mul_one, one_smul, Int.natAbs_one, one_pow, pow_one] using X.normer_mul 1 1 x
  have e := (mul_left_cancel₀ (X.normer_ne_zero 1 x) (h.symm.trans (mul_one _).symm))
  rw [geo, Nat.cast_one, e, one_pow, one_mul]

@[simp] lemma sec_one (l : ℕ) : X.sec 1 l = X.forms l := by
  ext
  rw [mem_sec, geo_one, one_pow, one_mul]

variable [MetricKit] [X.Algebraic]

lemma meter_pos (n l : ℕ) (w : World) (x : X) : 0 < X.meter n l w x :=
  pow_pos (X.weight_pos w _) _

lemma fee_nonneg (n l : ℕ) (w : World) (f : X → ℂ) (x : X) : 0 ≤ X.fee n l w f x :=
  mul_nonneg (w.v.nonneg _) (X.meter_pos _ _ _ _).le

lemma fee_geo (n l : ℕ) (w : World) (f : X → ℂ) (x : X) :
    X.fee 1 (n ^ 2 * l) w (X.geo n l f) x = X.fee n l w f x := by
  rw [fee, geo, fee, meter_one, map_mul, map_pow, pow_mul, meter,
    ← X.weight_normer_nat, mul_pow]
  ring

end SAV.AV
