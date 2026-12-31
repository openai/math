module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.SeedPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Dial

/-!
# Sensor cost as a function of shape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}

open Multiplicative

variable {L : ℝ} (I : Box L)

def center := ofAdd I.band.lo

def boost (M : ℝ) := ofAdd (Real.log (M * I.age))

lemma exp_boost {M : ℝ} (hM : 0 < M) :
    Real.exp (boost I M).toAdd = M * I.age :=
  Real.exp_log (mul_pos hM I.pos)

lemma moment :
    I.moment = I.age * (I.band.lower * (Real.exp I.band.len - 1)) := by
  have : I.band.lower * Real.exp I.band.len = I.band.upper := by
    rw [FBand.lower, FBand.len, ← Real.exp_add, add_sub_cancel, FBand.upper]
  rw [mul_sub, this, mul_one]
  rfl

variable (d : Dial B D C) (M : ℝ)

def setSeed := d.seed (center I) (boost I M)

lemma setSeed_rat (hd : IsCover B D) :
    (B.R.ofN C).Rational (setSeed I d M).X ∧
    (B.R.ofN C).Rational (setSeed I d M).Y :=
  ⟨d.hx.rat hd d.rx _, d.hy.rat hd d.ry _⟩

variable {M}

lemma setSeed_rd (hd : IsCover B D) (hM : 0 < M) :
    (B.R.ofN C).rd (setSeed I d M).X =
      (M * I.age * I.band.lower) * (B.R.ofN C).rd d.X ∧
    (B.R.ofN C).rd (setSeed I d M).Y =
      M * I.age * (B.R.ofN C).rd d.Y := by
  constructor
  · refine (d.hx.rd hd d.rx _).trans ?_
    congr 1
    change Real.exp ((boost I M).toAdd + I.band.lo) = _
    rw [Real.exp_add, exp_boost I hM, FBand.lower]
  · refine (d.hy.rd hd d.ry _).trans ?_
    rw [← exp_boost I hM]
    rfl

variable {t : Tape B.P L}

def quoteBase (t : Tape B.P L) (I : Box L) (c : ℝ) :=
  t.mult * (I.band.lower * I.age * c)

lemma startup_bound (valid : t.Valid) (hd : IsCover B D) (hM : 0 < M)
    (p : Nat.Primes) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
      ∀ I : Box L, I.band.len = x →
        startup t (rich p I) (setSeed I d M) < a * quoteBase t I (c I.age) := by
  obtain ⟨C₀, price⟩ := valid.price
  let K := 2 * (Real.exp x - 1) * (logPrime p + C₀ * Real.log (2 / x)) -
    M * (B.R.ofN C).rd d.X * x -
    M * (B.R.ofN C).rd d.Y * (Real.exp x - 1)
  refine ⟨fun b => b * (K+1) / a, ?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [zero_mul, zero_div] using
      (h.mul_const (K+1)).div_const a
  intro I hx
  obtain ⟨h₁, h₂⟩ := setSeed_rd I d hd hM
  unfold startup
  simp only [h₁, h₂, rich, slot]
  refine lt_of_le_of_lt (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left (price I _) (by norm_num)) le_rfl) le_rfl) ?_
  calc
    _ = quoteBase t I (I.age * K) := by
      rw [Box.mass, moment, hx, quoteBase]
      dsimp only [K]
      ring
    _ < quoteBase t I (I.age * (K + 1)) := by
      have := I.pos
      have := I.band.lower_pos
      have := valid.mult_pos
      unfold quoteBase
      gcongr; linarith
    _ = _ := by
      unfold quoteBase
      field_simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
