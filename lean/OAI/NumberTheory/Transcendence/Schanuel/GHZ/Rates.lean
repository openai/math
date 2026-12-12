module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh

/-!
# Widths and bit rates

Canonical posts indexed by bit sequences, translation between card-based
rates and bit rates, arithmetic, floor construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Filter Topology

variable {ι : Type}

/-- Bit register of the specified width sequence. -/
abbrev post (w : ThermalScale ι) (n : ι → ℕ) : ThermalReg w :=
  ThermalReg.mkOf w fun i => Fin (n i) → Bool

/-- The tautological config on `post`. -/
abbrev config (w : ThermalScale ι) (n : ι → ℕ) (i : ι) : Config (post w n i) :=
  Config.bits _

/-- Rate cost per bit. -/
def unit (eps : ℝ) := eps ^ 2 * Real.log 2

lemma unit_pos {eps : ℝ} (h : 0 < eps) : 0 < unit eps :=
  mul_pos (pow_pos h _) (Real.log_pos (by norm_num))

/-- Asymptotic width in rate units. -/
def Rate (w : ThermalScale ι) (n : ι → ℕ) (r : ℝ) : Prop :=
  Tendsto (fun i => (n i : ℝ) * unit (w.eps i)) w.U (𝓝 r)

variable {w : ThermalScale ι} {X : ThermalReg w} {n m : ι → ℕ} {r s : ℝ}

theorem rate_iff (c : ∀ i, Config (X i)) :
    Rate w (fun i => (c i).n) r ↔ X.HasRate r := by
  unfold Rate ThermalReg.HasRate
  have h i : ((c i).n : ℝ) * unit (w.eps i) =
      w.eps i ^ 2 * Real.log (X.dim i) := by
    unfold unit Frame.dim
    rw [(c i).card_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_left_comm]
  simp_rw [h]

theorem rate_of_warm (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Rate w (fun i => (c i).n) X.rate :=
  (rate_iff c).mpr hX.hasRate

lemma unit_lim (w : ThermalScale ι) :
    Tendsto (fun i => unit (w.eps i)) w.U (𝓝 0) := by
  simpa [unit] using (w.eps_lim.pow 2).mul_const (Real.log 2)

lemma rate_const (w : ThermalScale ι) (k : ℕ) : Rate w (fun _ => k) 0 := by
  simpa [Rate] using (unit_lim w).const_mul (k : ℝ)

namespace Rate

theorem hasRate (h : Rate w n r) : (post w n).HasRate r :=
  (rate_iff (X := post w n) (config w n)).mp h

theorem warm (h : Rate w n r) : (post w n).Warm :=
  h.hasRate.warm fun i => ⟨n i, (config w n i).card_eq⟩

theorem add (h : Rate w n r) (h' : Rate w m s) :
    Rate w (fun i => n i + m i) (r + s) := by
  simpa only [Rate, Nat.cast_add, add_mul] using Tendsto.add h h'

/-- Positive excess of one width over another. -/
theorem sub (h : Rate w n r) (h' : Rate w m s) :
    Rate w (fun i => n i - m i) (max (r - s) 0) := by
  rw [← sub_self s, max_sub_sub_right]
  refine ((Tendsto.max h h').sub h').congr fun i => ?_
  rw [sub_eq_iff_eq_add, ← add_mul, ← Nat.cast_add, Nat.sub_add_eq_max, Nat.cast_max,
    max_mul_of_nonneg _ _ (unit_pos (w.eps_pos i)).le]

lemma rate_zero_of_bounded (k : ℕ) (hn : ∀ i, n i ≤ k) : Rate w n 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rate_const w k)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (unit_pos (w.eps_pos i)).le)
    (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (unit_pos (w.eps_pos i)).le)

lemma half (h : Rate w n r) : Rate w (fun i => n i / 2) (r / 2) := by
  have hmod : Rate w (fun i => n i % 2) 0 :=
    rate_zero_of_bounded 2 fun i => (Nat.mod_lt _ (by decide)).le
  rw [← sub_zero r]
  refine ((Tendsto.sub h hmod).div_const _).congr fun i => ?_
  have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (n i) 2)
  push_cast at this
  rw [← sub_mul, ← this, add_sub_cancel_left]
  ring

end Rate

/-- A warm register has the same bit count as two copies of a
warm register together with a rate-zero remainder. -/
lemma halves (hX : X.Warm) (c : ∀ i, Config (X i)) :
    ∃ (Y Z : ThermalReg w) (d : ∀ i, Config (Y i)) (e : ∀ i, Config (Z i)),
      Y.Warm ∧ Z.Warm ∧ Z.rate = 0 ∧ ∀ i, (c i).n = (d i).n + (d i).n + (e i).n := by
  have h := rate_of_warm hX c
  have r : Rate w (fun i => (c i).n % 2) 0 :=
    Rate.rate_zero_of_bounded 2 fun i => (Nat.mod_lt _ (by decide)).le
  refine ⟨_, _, config w _, config w _, h.half.warm, r.warm, r.hasRate.rate, fun i => ?_⟩
  change (c i).n = (c i).n / 2 + (c i).n / 2 + (c i).n % 2
  omega

/-- Bit count corresponding to target rate `r`. -/
def tally (r eps : ℝ) : ℕ := ⌊r * (unit eps)⁻¹⌋₊

/-- The tally hits its target rate. -/
theorem rate_tally (w : ThermalScale ι) {r : ℝ} (hr : 0 ≤ r) :
    Rate w (fun i => tally r (w.eps i)) r := by
  have hu : Tendsto (fun i => (unit (w.eps i))⁻¹) w.U atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨unit_lim w, .of_forall fun i => unit_pos (w.eps_pos i)⟩)
  simpa only [Rate, tally, Function.comp_def, div_inv_eq_mul] using
    (tendsto_nat_floor_mul_div_atTop hr).comp hu

/-- Commonize two width sequences by adding the excess bits on
each side (at every index, not just eventually). -/
lemma common (hX : X.Warm) {Y : ThermalReg w} (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) :
    ∃ (E F : ThermalReg w) (e : ∀ i, Config (E i)) (f : ∀ i, Config (F i)),
      E.Warm ∧ F.Warm ∧ E.rate = max (Y.rate - X.rate) 0 ∧
      F.rate = max (X.rate - Y.rate) 0 ∧
      ∀ i, (c i).n + (e i).n = (d i).n + (f i).n := by
  have hc := rate_of_warm hX c
  have hd := rate_of_warm hY d
  exact ⟨_, _, config w _, config w _, (hd.sub hc).warm, (hc.sub hd).warm,
    (hd.sub hc).hasRate.rate, (hc.sub hd).hasRate.rate, fun i => by
      change (c i).n + ((d i).n - (c i).n) = (d i).n + ((c i).n - (d i).n)
      omega⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
