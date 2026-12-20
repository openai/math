module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Rim
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

def hueSign (a : v.Fˣ) : ℂ := if a ∈ (t.qU v).range then 1 else -1

@[no_expose] def swell (a : v.F) : ℂ := t.strike v a / t.strike v 1

lemma swell_one : t.swell v 1 = 1 := div_self (t.strike_ne v one_ne_zero)

lemma strike_swell (a : v.F) : t.strike v a = t.swell v a * t.strike v 1 :=
  (div_mul_cancel₀ _ (t.strike_ne v one_ne_zero)).symm

lemma swell_ne {a : v.F} (ha : a ≠ 0) : t.swell v a ≠ 0 :=
  div_ne_zero (t.strike_ne v ha) (t.strike_ne v one_ne_zero)

variable [CFT.Post]

lemma shade_index : (t.qU v).range.index = if t.Split v then 1 else 2 := by
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.qU_range v w,CFT.Post.index,Flight.stretch,t.two]

lemma shade_split (hs : t.Split v) : (t.qU v).range = ⊤ := by
  rw [← Subgroup.index_eq_one,shade_index,ite_eq_left hs]

lemma shade_mul (a b : v.Fˣ) : a * b ∈ (t.qU v).range ↔
    (a ∈ (t.qU v).range ↔ b ∈ (t.qU v).range) := by
  by_cases hs : t.Split v
  · simp [t.shade_split v hs]
  exact Subgroup.mul_mem_iff_of_index_two (by rw [t.shade_index,ite_eq_right hs])

lemma hueSign_mul (a b : v.Fˣ) : t.hueSign v (a*b) = t.hueSign v a * t.hueSign v b := by
  by_cases h : a ∈ (t.qU v).range <;> by_cases k : b ∈ (t.qU v).range <;>
    simp [-MonoidHom.mem_range,hueSign,shade_mul,h,k]

def overtone (a : v.Fˣ) := v.mass a * t.strike v a

lemma overtone_congr {a b : v.Fˣ} (h : a ∈ (t.qU v).range ↔ b ∈ (t.qU v).range) :
    t.overtone v a = t.overtone v b := by
  have : b⁻¹ * a ∈ (t.qU v).range := by rwa [shade_mul,Subgroup.inv_mem_iff,iff_comm]
  obtain ⟨u,e⟩ := this
  rw [show a = b * t.qU v u by rw [e,mul_inv_cancel_left], overtone,overtone,Units.val_mul,
      mass_mul,Complex.ofReal_mul,mul_assoc]
  exact congrArg (_ * ·) (t.strike_scale v b.ne_zero u)

lemma overtone_opposite (d : v.Fˣ) (hd : d ∉ (t.qU v).range) :
    t.overtone v 1 + t.overtone v d = 0 := by
  have ns : ¬ t.Split v := fun hs => hd (by rw [t.shade_split v hs]; trivial)
  have fixed (u : v.Fˣ) :
      t.overtone v u + t.overtone v (d*u) = t.overtone v 1 + t.overtone v d := by
    by_cases h : u ∈ (t.qU v).range
    · congr 1 <;> apply overtone_congr <;> simp [-MonoidHom.mem_range,shade_mul,h]
    rw [add_comm]
    congr 1 <;> apply overtone_congr <;> simp [-MonoidHom.mem_range,shade_mul,h,hd]
  obtain ⟨A,k,o,h1,z,g⟩ := t.rim v ns
  obtain ⟨i,e⟩ := g _ one_ne_zero
  simp only [one_mul] at i e
  obtain ⟨j,h⟩ := g _ d.ne_zero
  have pos : 0 < ∫ x in A, (v.mass x)⁻¹ ∂Measure.addHaar := by
    have cont : Continuous v.mass := continuous_norm.pow _
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine (o.measure_pos Measure.addHaar ⟨1,h1⟩).trans_le (measure_mono fun x hx => ?_)
      exact ⟨inv_ne_zero (mass_pos v (z x hx)).ne',hx⟩
    · exact .of_forall fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
    · exact (cont.continuousOn.inv₀ (fun x hx => (mass_pos v (z x hx)).ne')).integrableOn_compact k
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
  rw [mul_zero, ← integral_complex_ofReal, ← integral_mul_const]
  have eq : Set.EqOn (fun x => ((v.mass x)⁻¹ : ℝ) * (t.overtone v 1 + t.overtone v d))
      (fun x => t.strike v x + v.mass d * t.strike v (d.val * x)) A := by
    intro x hx
    dsimp only
    rw [← fixed (Units.mk0 x (z x hx)),overtone,overtone,Units.val_mul,Units.val_mk0,
        mass_mul,Complex.ofReal_mul,Complex.ofReal_inv,
        inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr (mass_pos v (z x hx)).ne')]
    ring
  rw [setIntegral_congr_fun k.measurableSet eq, integral_add i (j.integrable.const_mul _),
      integral_const_mul, e,h,mul_zero,zero_add]

lemma swell_unit (a : v.Fˣ) : t.swell v a = t.hueSign v a / v.mass a := by
  rw [swell, div_eq_div_iff (t.strike_ne v one_ne_zero)
    (Complex.ofReal_ne_zero.mpr (mass_pos v a.ne_zero).ne'),mul_comm]
  change t.overtone v a = _
  have : t.overtone v 1 = t.strike v 1 := by simp [overtone,Spot.mass]
  rw [← this,hueSign]
  split
  next h =>
    rw [one_mul]
    exact t.overtone_congr v (iff_of_true h (Subgroup.one_mem _))
  next h =>
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact t.overtone_opposite v a h)

lemma swell_mul {a b : v.F} (ha : a ≠ 0) (hb : b ≠ 0) :
    t.swell v (a*b) = t.swell v a * t.swell v b := by
  obtain ⟨a,rfl⟩ := isUnit_iff_ne_zero.mpr ha
  obtain ⟨b,rfl⟩ := isUnit_iff_ne_zero.mpr hb
  rw [← Units.val_mul,swell_unit,swell_unit,swell_unit,hueSign_mul,Units.val_mul,mass_mul,
      Complex.ofReal_mul,div_mul_div_comm]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
