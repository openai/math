module
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.Ruler
public import OAI.NumberTheory.Langlands.Soloist

/-!
# Unit with target smooth weight and finite scanner speed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Filter _root_.Topology

/-- MS density with thermal speed parameter L, weight
set by target (rather than realized rational repetition rate). -/
def Gears.finiteDensity (q : Gears) (x : Chip) (m : Micro) (L : ℝ) : ℝ :=
  let a := x.amp m * √(x.smoothW m) * L
  q.haar⁻¹ * (m.M * m.gain * a / √(2 * π)) ^ q.g

theorem Gears.finiteDensity_div (q : Gears) (x : Chip) (m : Micro) (L : ℝ) :
    q.finiteDensity x m L / q.density x m =
      (√(x.smoothW m / m.wt (x.smoothW m)) * (L / q.lam m)) ^ q.g := by
  simp only [finiteDensity, density, scan]
  rw [mul_div_mul_comm, div_self (by positivity), one_mul, ← div_pow,
    sqrt_div (x.smoothW_pos m).le]
  congr 1
  field_simp

variable {I : Type*} {U : UFrame I} {q : Gears}

namespace BigMicro

variable {m : I → Micro}

theorem realized_weight (h : BigMicro U m) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    Tendsto (fun i => (m i).wt (w i) / w i) U.f (𝓝 1) := by
  have t := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_add 1
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun i => (one_le_div (hw i)).mpr ((m i).le_wt (hw i))) ?_
  intro i
  exact (div_le_iff₀' (hw i)).mpr ((m i).wt_le (hw i))

theorem finiteDensity (h : BigMicro U m) (x : Chip) {L : I → ℝ}
    (hL : Tendsto (fun i => L i - q.lam (m i)) U.f (𝓝 0)) :
    Tendsto (fun i => q.finiteDensity x (m i) (L i) / q.density x (m i)) U.f (𝓝 1) := by
  obtain ⟨c,hc,hq⟩ := q.lam_bdd
  have t : Tendsto (fun i => L i / q.lam (m i)) U.f (𝓝 1) := by
    have hb := hL.norm.div_const c
    rw [norm_zero, zero_div] at hb
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hb)
    rw [div_sub_one (q.lam_pos _).ne', norm_div, Real.norm_of_nonneg (q.lam_pos _).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hq _).1
  have hw := h.realized_weight fun i => x.smoothW_pos (m i)
  have d := ((hw.inv₀ one_ne_zero).sqrt.mul t).pow q.g
  simpa only [Gears.finiteDensity_div, inv_div, inv_one, sqrt_one, mul_one, one_pow] using d

end BigMicro

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Station

/-- Unit (`force:dA`) at literal Gaussian mass, cube volume,
and `finiteDensity` with thermal speed parameter L as function of Micro. -/
def finiteUnit (r : Station I l y) (q : Gears) (L : Micro → ℝ) (A : Badges)
    (f : ℕ → Badge) (i : I) : ℝ :=
  ∏ z ∈ A.slots,
    S.actualBoost ((r.s i).ratio (f z)) (r.x (f z)) (r.micro i (f z)) *
    ∏ b ∈ A.atSlot z,
      let m := r.micro i b
      m.actualMass * q.finiteDensity (r.x b) m (L m) * S.actualMu (r.x b) m

variable {r : Station I l y} {A : Badges} {f : ℕ → Badge}

theorem Valid.finiteUnit (h : r.Valid U A) (hf : r.ActualFastest U A f)
    (hq : q.Standard S) {L : Micro → ℝ}
    (hL : ∀ m : I → Micro, BigMicro U m →
      Tendsto (fun i => L (m i) - q.lam (m i)) U.f (𝓝 0)) :
    Tendsto (fun i => r.finiteUnit q L A f i / r.unit q A i) U.f (𝓝 1) := by
  have t := tendsto_finsetProd A.slots fun z _ => tendsto_finsetProd (A.atSlot z) fun b hb =>
    have hm := h.flight.big b (Badges.mem_atSlot.mp hb).1
    hm.finiteDensity (r.x b) (hL _ hm)
  have e := (h.actualUnit hf hq).mul t
  simp only [Finset.prod_const_one, mul_one] at e
  refine e.congr fun i => ?_
  rw [div_mul_eq_mul_div]
  congr 1
  rw [Station.actualUnit, Station.finiteUnit, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun b _ => ?_)
  simp only [Gears.actualCost]
  field_simp

end Station

namespace Festival

open ArithmeticIntersections Arith Compression

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [LengthComplete B.R.G] (g : Festival B T R)

/-- A finite thermal speed on the unit-rate generic geometry. -/
def finiteSpeed (m : Micro) : ℝ :=
  ruler (g.sky.gen.pull (R 1)) (g.tuner.scale m) (Ruler.box (g.tuner.scale m))

variable [ThermalAPI] {g}

theorem Calibrated.finiteSpeed (hg : g.Calibrated p) (m : I → Micro)
    (hm : BigMicro U m) :
    Tendsto (fun i => g.finiteSpeed (m i) - g.lam (m i)) U.f (𝓝 0) := by
  have t := Ruler.close_box (hg.gen 1) g.tuner hm
  refine t.congr fun i => ?_
  rw [← hg.lam 1]
  rfl

theorem Calibrated.finiteUnit (hg : g.Calibrated p)
    {r : Station I l y} {A : Badges} {f : ℕ → Badge} (h : r.Valid U A)
    (hf : r.ActualFastest U A f) (hq : (g.gears S.chassis).Standard S) :
    let q := g.gears S.chassis
    Tendsto (fun i => r.finiteUnit q g.finiteSpeed A f i / r.unit q A i) U.f (𝓝 1) :=
  h.finiteUnit hf hq hg.finiteSpeed

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications
