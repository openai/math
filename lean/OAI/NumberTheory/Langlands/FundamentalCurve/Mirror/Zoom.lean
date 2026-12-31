module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate

/-! Scaling probes on plates by rationals. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}


open scoped NNReal

section
omit [Phases] [Division] [TorsionData] [UnaryLaws]

@[simp] lemma coe_gain (a) : (gain a : ℝ) = (a:ℝ)^2 := rfl

lemma gain_mul (a b : ℤ) : gain (a*b) = gain a * gain b :=
  NNReal.eq (by simp [mul_pow])

@[simp] lemma gain_one : gain 1 = 1 := NNReal.eq (by simp only [coe_gain,Int.cast_one,one_pow,NNReal.coe_one])

private lemma approx {x : ℝ} (hx : 0 ≤ x) :
    ∃ a b : ℕ → ℤ, (∀ i, NeZero (a i)) ∧ (∀ i, NeZero (b i)) ∧
      Tendsto (fun i => ((gain (a i) / gain (b i) : ℝ≥0) : ℝ)) atTop (𝓝 x) := by
  obtain ⟨q,-,hp,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto (√x)
  refine ⟨fun i => (q i).num, fun i => (q i).den,
    fun i => ⟨Rat.num_ne_zero.mpr (by
      exact_mod_cast ((Real.sqrt_nonneg x).trans_lt (hp i)).ne')⟩,
    fun i => ⟨by dsimp only; exact_mod_cast (q i).den_ne_zero⟩, ?_⟩
  conv_rhs => rw [←Real.sq_sqrt hx]
  refine (hq.pow 2).congr (fun i => ?_)
  simp only [NNReal.coe_div,coe_gain,Int.cast_natCast,← div_pow]
  rw [Rat.cast_def]

end

namespace Plate

variable (d : Plate W s)

/-- Zoom by a/b on probes, i.e. (a/b)² on widths. -/
@[instance_reducible] def zoom (a b : ℤ) [NeZero b] : Plate W s where
  a := d.a.pre (a • AddMonoidHom.id _)
  n := b * d.n
  backed := d.backed.pre _
  iso := d.iso.pre _
  ne := mul_ne_zero (NeZero.ne b) d.ne

variable [PhaseLaws] [TorsionLaws] [Random.API]

lemma par_zoom (a b : ℤ) [NeZero b] [NeZero a] (p) :
    (d.zoom a b).par p = (gain a / gain b) • d.par p := by
  change d.a.room.par (b*d.n) (a • p) = _
  rw [Mosaic.par_scale d.a.room d.n, gain_mul,inv_mul_eq_div]
  congr 1
  rw [mul_comm (gain b)]
  field_simp [gain_ne]

end Plate



variable [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI.{0}]

lemma Roll.scale (r : Roll W s) {x : ℝ} (hx : 0 ≤ x) :
    ∃ q : Roll W s, ∀ {n} {F : FlagChain (Sb X) n} {t w}, Rides r F t w →
      Rides q F (x • t) (x^2 • w) := by
  obtain ⟨a,b,_,_,h⟩ := approx hx
  let c i := gain (a i) / gain (b i)
  refine ⟨fun i => (r i).zoom (a i) (b i), ?_⟩
  intro n F t w hr
  refine ⟨fun y => mul_nonneg (sq_nonneg x) (hr.1 y),fun p => ?_⟩
  obtain ⟨f,g,hf,hg,he⟩ := hr.2 p
  refine ⟨fun i j => c i*f i j,fun i => (c i:ℝ)^2*g i,
    tendsto_pi_nhds.mpr (fun j => ?_), (h.pow 2).mul hg, fun i => ?_⟩
  · rw [Pi.smul_apply,show diag (x • t j) (way p) = x * diag (t j) (way p) by
      simp [diag,form]; ring]
    exact h.mul (tendsto_pi_nhds.mp hf j)
  · rw [Plate.par_zoom]
    exact (he i).scale _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
