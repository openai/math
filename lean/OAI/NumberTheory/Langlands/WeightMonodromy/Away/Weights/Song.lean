module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Cruise
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Echo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Lift
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Pulse
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rounding

/-!
# Encoding pulses by activating gates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

namespace Song

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands
open NumberField Real

variable {d r : ℕ} (s : Shift d r)

def weight : ℝ := ∑ j, |(s.p j : ℝ)|

/-- Output attenuation factor. -/
def factor (D : ℝ) : ℝ := 1 + D + weight s * 2

lemma weight_nonneg : 0 ≤ weight s := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma factor_pos {D} (h : 0 < D) : 0 < factor s D := by
  unfold factor
  linarith [weight_nonneg s]

variable {k : ℕ} (D : ℝ)

/-- Coefficient on a normalized phase. -/
def coeff (j : Fin (d + 1)) : ℝ := s.p j / factor s D

lemma coeff_mild (hk : 0 < k) (h : 0 < D)
    {x : ℝ} (hx : |x - 0| ≤ 2 / k) (j) : |coeff s D j * x| * k ≤ 1 := by
  rw [sub_zero, le_div_iff₀ (by positivity)] at hx
  have hp : |(s.p j : ℝ)| ≤ weight s :=
    Finset.single_le_sum (f := fun i => |(s.p i : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rw [abs_mul, mul_assoc, coeff, abs_div, abs_of_pos (factor_pos s h),
    div_mul_eq_mul_div, div_le_one (factor_pos s h)]
  refine le_trans (mul_le_mul hp hx (by positivity) (weight_nonneg s)) ?_
  unfold factor
  linarith

def floorSlope : ℝ := (D⁻¹ / 2) / factor s D

lemma floor_pos (h : 0 < D) : 0 < floorSlope s D :=
  div_pos (by positivity) (factor_pos s h)

lemma coeff_loud (hk : 0 < k) (h : 0 < D)
    (he : weight s * (2 / k) ≤ D⁻¹ / 2)
    (x y : Fin (d + 1) → ℝ) (hx : ∀ j, |x j - y j| ≤ 2 / k)
    (hy : (∑ j, s.p j * y j) ∈ Set.Icc D⁻¹ D) :
    (∑ j, coeff s D j * x j) ∈ Set.Icc (floorSlope s D) 1 := by
  have g : |(∑ j, s.p j * x j) - ∑ j, s.p j * y j| ≤ weight s * (2 / k) := by
    rw [← Finset.sum_sub_distrib, weight, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    gcongr
    exact hx j
  simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div]
  constructor
  · rw [floorSlope, div_le_div_iff_of_pos_right (factor_pos s h)]
    linarith only [hy.1, (abs_le.mp g).1, he]
  · have h' : weight s * (2 / k) ≤ weight s * 2 :=
      mul_le_mul_of_nonneg_left (div_le_self (by norm_num) (by exact_mod_cast hk))
        (weight_nonneg s)
    rw [div_le_one (factor_pos s h)]
    unfold factor
    linarith only [hy.2, (abs_le.mp g).2, h']

open Lift

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {I : Type} [Fintype I]
variable {a b : ℕ}

structure Tune (E K : Type) [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (a b k : ℕ) where
  c : Codec E K
  χ : 𝓞 E →+* 𝓞 E
  σ : E →+* ℂ
  κ : ℝ
  ba : b ≤ a
  large : 2 < k

variable (T : Tune E K a b k)

def ledger (A : I → Word K a) : Cruise.Ledger (Mat K a I) where
  has v m x := Paid T.c T.χ T.σ T.κ T.ba A v (m / (k : ℝ) ^ 12) x
  zero := by simpa using Paid.zero
  neg := Paid.neg
  add := by intros; rw [Nat.cast_add, add_div]; exact Paid.add ‹_› ‹_›

def phase (A : I → Word K a) (y : Mat K a I) : ℝ :=
  T.κ * re T.σ (outer T.c T.χ T.ba A y) / Cruise.R k

private lemma mass_bound (hk : 2 < k) {m} (hm : m ≤ Cruise.M k + Cruise.R k)
    (z : ZMod k) : z.val * (m / (k : ℝ) ^ 12) ≤ 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [← mul_div_assoc, div_le_one (by positivity)]
  have hm' : m ≤ k ^ 11 := calc
    _ ≤ k ^ 7 + k ^ 10 := hm
    _ ≤ k ^ 10 + k ^ 10 := by gcongr; omega
    _ ≤ k ^ 11 := by rw [← two_mul, pow_succ' _ 10]; gcongr
  exact_mod_cast (Nat.mul_le_mul (ZMod.val_lt z).le hm').trans_eq (pow_succ' k 11).symm

lemma phase_near {A : I → Word K a} {u : Mat K a I} {x}
    (hn : Cruise.Near (ledger T A) k u x) :
    ∃ y, |y - x| ≤ 2 / k ∧
      Few (payCost T.c I) (fun w : ZMod k × Mat K a I =>
        phase T A (w.2 + w.1.val • u) - phase T A w.2 - y * w.1.val) := by
  obtain ⟨m, hm, y, hp, hy⟩ := hn
  refine ⟨_, hy, ?_⟩
  change Paid _ _ _ _ _ _ _ _ _ at hp
  have g := pay (fun w : ZMod k × Mat K a I => w.2) _ _
    (fun w => (hp.nsmul w.1.val).mono (mass_bound T.large hm w.1))
  apply (g.map (· / Cruise.R k)).congr
  intro
  unfold phase
  ring

variable {n : ℕ} {V : BandID n d → Type}
variable (A : Sigma V → I → Word K a) {ε : ℝ}

def signal (v : Sigma V) (y : Mat K a I) : ZMod k :=
  Rounding.modFloor k (coeff s D v.1.2 * phase T (A v) y)

lemma mild (hd : 0 < D) (ok : Rounding.MildGood (payCost T.c I) k ε)
    (u : Sigma V → Mat K a I) (hu : ∀ v, Cruise.Near (ledger T (A v)) k (u v) 0) :
    Mild (signal s D T A) ε u := by
  have hk := T.large
  have : NeZero k := ⟨by omega⟩
  intro v
  obtain ⟨x, hx, h⟩ := phase_near T (hu v)
  unfold amount signal
  apply Rounding.mild ok (coeff_mild s D (by omega) hd hx v.1.2) _ _ Prod.fst
  apply (h.map (coeff s D v.1.2 * ·)).congr
  intro
  ring

variable {i : Fin n}

lemma track_cost (v : ∀ j, V (i, j)) (hv : tracks s A i v) :
    Few (baseCost T.c s I)
      (fun y => ∑ j, coeff s D j * phase T (A (site v j)) y) := by
  obtain ⟨u, hu⟩ := hv
  apply ((baseline T.c T.χ T.ba s _ u hu).map
    (fun z => (T.κ / (factor s D * Cruise.R k)) * re T.σ z)).congr
  intro y
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, zsmul_eq_mul]
  unfold phase coeff
  ring

def loudCost (c : Codec E K) (I : Type) [Fintype I] : ℕ :=
  (∏ _ : Fin (d + 1), payCost c I) * baseCost c s I

lemma audible (hm : SparseMatching) (hd : 0 < D)
    (ok : Rounding.LoudGood (d + 1) (loudCost s T.c I) k ε (floorSlope s D))
    (he : weight s * (2 / k) ≤ D⁻¹ / 2)
    (u : Sigma V → Mat K a I)
    (z : Sigma V → ℝ) (hu : ∀ v, Cruise.Near (ledger T (A v)) k (u v) (z v))
    (v : ∀ j, V (i, j)) (hv : tracks s A i v)
    (hz : (∑ j, s.p j * z (site v j)) ∈ Set.Icc D⁻¹ D) :
    Audible (signal s D T A) ε u v := by
  have hk := T.large
  have : NeZero k := ⟨by omega⟩
  choose x hx h using fun j => phase_near T (hu (site v j))
  have l := coeff_loud s D (by omega) hd he x _ hx hz
  apply Rounding.loud hm ok (floor_pos s D hd) l.1 l.2
    (fun j (w : ZMod k × Mat K a I) =>
      coeff s D j * phase T (A (site v j)) (w.2 + w.1.val • u (site v j))) Prod.fst
  apply (((Few.pi h).map fun f => ∑ j, coeff s D j * f j).add
    ((track_cost s D T A v hv).comp Prod.snd)).congr
  intro w
  rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Ready (c : Codec E K) (I : Type) [Fintype I]
    (s : Shift d r) (D : ℝ) (h n k a b : ℕ) (ε : ℝ) : Prop where
  large : 2 < k
  ba : b ≤ a
  scaleMid : (k : ℝ) ^ h * (c.C * c.base ^ b) ≤ (1 / k ^ 12) * c.base ^ a
  scaleTip : (k : ℝ) ^ h * k ^ h ≤ (1 / k ^ 12) * c.base ^ b
  mild : Rounding.MildGood (payCost c I) k ε
  loud : Rounding.LoudGood (d + 1) (loudCost s c I) k ε (floorSlope s D)
  wt : weight s * (2 / k) ≤ D⁻¹ / 2
  room : (k : ℝ) * Nat.card (Mat K a I) ≤ 2 ^ k
  noise : Cruise.noise (n * (d + 1)) / k ≤ ε
  size : log (Nat.card (ZMod k × ZMod k × Mat K a I)) ≤ n / 2 * log k

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable [∀ b, Fintype (V b)]
variable {D s} {h : ℕ}

/-- Encoding pulses as a family of echoing translations. -/
theorem echo (hm : SparseMatching) (walk : RankMotion.WalkTheorem)
    [Normal ℚ E] (hd : 0 < D) {c : Codec E K} {σ : E →+* ℂ} {κ : ℝ}
    (ok : Ready c I s D h n k a b ε) (Z : Chart X V)
    (hp : Pulse c σ s D κ h k A Z) :
    ∃ t : Sigma V → Mat K a I → ZMod k, Echo t Z ε (tracks s A) := by
  obtain ⟨χ, hχ, hb, hre⟩ := conjugation σ
  let T : Tune E K a b k := ⟨c, χ, σ, κ, ok.ba, ok.large⟩
  obtain ⟨μ, start⟩ := Cruise.exists_start walk (fun v => ledger T (A v)) ok.large ok.room (blocks Z)
  refine ⟨signal s D T A, μ, fun u hu => mild s D T A hd ok.mild _ (start.baseline u hu),
    fun i => ?_⟩
  obtain ⟨J, _, q, δ, B, t, he, hg, hjoin, g⟩ := hp i
  obtain ⟨ν, η, hη, cl, hn⟩ := start.fire he hg (fun j => kick c χ ok.ba (B j))
    (fun v j => speed σ κ (t v j))
    (by
      intro v j hj
      have hv := hjoin v j hj
      refine ⟨?_, hv.slow⟩
      change Paid c χ σ κ ok.ba (A v) (kick c χ ok.ba (B j)) _ _
      rw [Nat.cast_one, speed, ← hre]
      apply paid_kick hχ hb _ _ hv.dot _ ok.scaleMid ok.scaleTip
      rw [house, canonicalEmbedding.norm_le_iff]
      exact hv.size)
  refine ⟨ν, η, hη.trans ok.noise, cl, fun u hu v hv => ?_⟩
  exact audible s D T A hm hd ok.loud ok.wt _ _ (hn u hu) v hv (g v)

end Song
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
