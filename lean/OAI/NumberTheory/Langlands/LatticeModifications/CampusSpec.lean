module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quota
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Check the leading-term station units

This file writes the formulas with literal Gaussian probabilities
and Haar cube measures as in MS `rates:tail`, `force:word`.
Our working units (`mass`, `unit`) use asymptotic equivalents. We
prove equivalence for the **word** units (no per-index uniformity
issue from accumulating scanner/worker factors).

Here calibration of Haar is an
explicit input (`Gears.Standard`). We keep the scanner calibration
(`Gears.lam`, used in `Gears.density`) unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ProbabilityTheory Filter _root_.Topology MGL

variable {I : Type*} {U : UFrame I}

namespace Micro

variable (m : Micro)

def pZero := (gaussianReal 0 (m.nu ^ 2).toNNReal).real (Set.Ici (m.M * m.nu ^ 2))

def actualMass := m.pZero ^ Fintype.card m.Leaf

theorem pZero_eq : m.pZero = m.leafTail 0 := by
  rw [pZero, Normal.gaussian_sq_Ici m.nu_pos, leafTail_eq_normal]
  congr 1
  rw [add_zero, sq, sq, mul_div_cancel_right₀ _ m.peak_pos.ne',
    ← mul_assoc, mul_div_cancel_right₀ _ m.nu_pos.ne']
  rfl

theorem actualMass_eq : m.actualMass = (⊤ : TrimBits).lot m 0 := by
  have fee (l : m.Leaf) : m.fee 0 l = 0 := by cases l <;> simp [Micro.fee]
  simp [actualMass, pZero_eq, TrimBits.lot, fee]

end Micro

theorem BigMicro.actualMass {m : I → Micro} (h : BigMicro U m) :
    Tendsto (fun i => (m i).actualMass / (m i).mass) U.f (𝓝 1) := by
  have b : ∀ᶠ _ in U.f, |(0:ℝ)| ≤ 0 := by simp
  simpa [Micro.actualMass_eq, TrimBits.quota] using h.lot (s := fun _ => 0) b (fun _ => ⊤)

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def FieldSetup.actualMu (x : Chip) (m : Micro) : ℝ :=
  (Offset.Haar S.n F S.b).real ((S.chartAt x.style).cube (x.side m))

def Gears.Standard (q : Gears) : Prop :=
  q.g = S.g ∧ q.haar = S.chart.c ∧ S.chart.OK (Offset.Haar S.n F S.b)

variable {S} {q : Gears}

theorem BigMicro.actualMu {m : I → Micro} (h : BigMicro U m)
    (hq : q.Standard S) (x : Chip) :
    Tendsto (fun i => S.actualMu x (m i) / q.mu x (m i)) U.f (𝓝 1) := by
  have ok (k : CubeStyle) : (S.chartAt k).OK (Offset.Haar S.n F S.b) := by
    by_cases v : S.viewable k
    · rw [S.chartAt_styled k v]
      exact v.1
    cases k with
    | none => exact hq.2.2
    | some p =>
      rw [FieldSetup.chartAt, FieldSetup.tryStyle, ite_eq_right v]
      exact hq.2.2
  have t := (ok x.style).calibrated.comp (h.side_small x)
  rw [show (S.chartAt x.style).c = S.chart.c from rfl] at t
  have e := t.div_const S.chart.c
  rw [div_self S.chart.pos.ne'] at e
  refine e.congr (fun i => ?_)
  simp only [Function.comp_apply, FieldSetup.actualMu, Gears.mu, hq.1, hq.2.1]
  ring

variable (S)

def Gears.actualCost (q : Gears) (x : Chip) (m : Micro) : ℝ :=
  m.actualMass * q.density x m * S.actualMu x m

def FieldSetup.actualBoost (a : ℝ) (x : Chip) (m : Micro) : ℝ :=
  a * (x.speed m ^ S.clock.totalDim / S.actualMu x m)

variable {S} {m : I → Micro}

lemma BigMicro.actualCost (h : BigMicro U m) (hq : q.Standard S) (x : Chip) :
    Tendsto (fun i => q.actualCost S x (m i) / q.cost x (m i)) U.f (𝓝 1) := by
  have t := h.actualMass.mul (h.actualMu hq x)
  rw [one_mul] at t
  refine t.congr fun i => ?_
  rw [Gears.actualCost, Gears.cost, mul_div_mul_comm, mul_div_mul_comm,
    div_self (q.density_pos ..).ne', mul_one]

lemma BigMicro.actualBoost (h : BigMicro U m) (hq : q.Standard S) (x : Chip)
    {a : I → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun i => S.actualBoost (a i) x (m i) /
      q.boost S.clock.totalDim (a i) x (m i)) U.f (𝓝 1) := by
  have t := (h.actualMu hq x).inv₀ one_ne_zero
  rw [inv_one] at t
  refine t.congr fun i => ?_
  have nz : x.speed (m i) ^ S.clock.totalDim ≠ 0 := by positivity
  rw [FieldSetup.actualBoost, Gears.boost, mul_div_mul_comm,
    div_self (ha i).ne', one_mul, div_div_div_comm, div_self nz, one_div]

namespace Station

variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} (r : Station I l y)

def actualMass (A : Badges) (i : I) : ℝ := ∏ b ∈ A, (r.micro i b).actualMass

def ActualFastest (U : UFrame I) (A : Badges) (f : ℕ → Badge) : Prop :=
  ∀ z ∈ A.slots, f z ∈ A.atSlot z ∧
    ∀ᶠ i in U.f, ∀ b ∈ A.atSlot z, b ≠ f z →
      (r.x b).speed (r.micro i b) < (r.x (f z)).speed (r.micro i (f z))

/-- MS `force:dA`, with a choice `f` of fastest in each slot. -/
def actualUnit (q : Gears) (A : Badges) (f : ℕ → Badge) (i : I) : ℝ :=
  ∏ z ∈ A.slots,
    S.actualBoost ((r.s i).ratio (f z)) (r.x (f z)) (r.micro i (f z)) *
    ∏ b ∈ A.atSlot z, q.actualCost S (r.x b) (r.micro i b)

variable {r} {A : Badges}

theorem Valid.actualMass (h : r.Valid U A) :
    Tendsto (fun i => r.actualMass A i / r.mass A i) U.f (𝓝 1) := by
  simp only [Station.actualMass, Station.mass, Badges.mass, ← Finset.prod_div_distrib]
  rw [show (1:ℝ) = ∏ _b ∈ A, (1:ℝ) by simp]
  exact tendsto_finsetProd _ fun b hb => (h.flight.big b hb).actualMass

theorem Valid.exists_fastest (h : r.Valid U A) :
    ∃ f, r.ActualFastest U A f := by
  choose! f hf using fun z hz => h.flight.fastest (z := z) hz
  refine ⟨f,fun z hz => ?_⟩
  obtain ⟨mem,fast⟩ := hf z hz
  refine ⟨mem,(eventually_all_finset _).mpr fun b hb =>
    eventually_all.mpr fun ne => ?_⟩
  exact (fast b hb ne).eventually_speed_lt
    (h.flight.big _ (Badges.mem_atSlot.mp mem).1)
    (h.flight.big _ (Badges.mem_atSlot.mp hb).1)

theorem Valid.actualUnit (h : r.Valid U A)
    {f} (hf : r.ActualFastest U A f) (hq : q.Standard S) :
    Tendsto (fun i => r.actualUnit q A f i / r.unit q A i) U.f (𝓝 1) := by
  simp only [Station.actualUnit, Station.unit, Badges.unit, ← Finset.prod_div_distrib]
  rw [show (1:ℝ) = ∏ _z ∈ A.slots, (1:ℝ) by simp]
  refine tendsto_finsetProd _ fun z hz => ?_
  obtain ⟨mem,fast⟩ := hf z hz
  have t := ((h.flight.big _ (Badges.mem_atSlot.mp mem).1).actualBoost hq (r.x (f z))
    (fun i => (r.s i).ratio_pos (f z))).mul
      (tendsto_finsetProd (A.atSlot z) fun b hb =>
        (h.flight.big b (Badges.mem_atSlot.mp hb).1).actualCost hq (r.x b))
  rw [Finset.prod_const_one, mul_one] at t
  refine t.congr' (fast.mono fun i hi => ?_)
  dsimp only
  rw [q.unit_eq _ _ _ _ mem hi, Finset.prod_div_distrib, mul_div_mul_comm]

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
