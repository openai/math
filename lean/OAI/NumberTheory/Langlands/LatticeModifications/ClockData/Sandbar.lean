module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Retune
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Retune with simultaneous denominator control

See also Retune. For each chip we can ask for its *effective*
weighted prices `w`, and also its onset-length product `D` (enters the
price of resolution in rank units), entirely independently (except D=1
in dimension zero). Here
prices are in sign-normalized panel coordinates, include chip width,
and as to leg entries are ordered with ratio <p. Auxiliary prices merely
positive. Folded presentation. Thus the formula can speak richly on
public geometric inputs/outputs, even though the arithmetic
implementation must use the **actual chosen** hardware.

We can even play sequences converging to these data,
realizing exact prices and products eventually,
with converging clocks, not varying the chosen width.

See also Windlass (more on geometric pricing).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false

open Filter
open scoped Topology

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

structure Played (p : ℕ) (l : List Leg) (w : c.Panel → ℝ) (D z : ℝ) (t : c.Color) : Prop where
  strict : c.Strict l t
  spread : c.Spread (Real.log p) t
  width : 0 < z
  fee : z • c.span (c.len t) = w
  base : ∏ i, c.len t (c.onset i) ^ c.dim i = D

lemma product_pos (onset : c.Panel → ℝ) (h : ∀ i, 0 < onset i) :
    0 < ∏ i, onset i ^ c.dim i :=
  Finset.prod_pos fun i _ ↦ pow_pos (h i) _

lemma product_one (onset : c.Panel → ℝ) (zero : c.totalDim = 0) :
    ∏ i, onset i ^ c.dim i = 1 := by
  have zero' i : c.dim i = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _) |>.mp zero i
      (Finset.mem_univ i)
  simp [zero']

private def zoom (D Y : ℝ) := Real.exp (Real.log (Y/D) / c.totalDim)

variable {c} {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}
  {D z : ℝ} {t : c.Color}

private lemma zoomed {Y : ℝ} (pd : 0 < D) (py : 0 < Y) (tot : c.totalDim = 0 → Y = 1)
    (base : ∏ i, c.len t (c.onset i) ^ c.dim i = D) :
    ∏ i, (c.zoom D Y * c.len t (c.onset i)) ^ c.dim i = Y := by
  by_cases zero : c.totalDim = 0
  · exact (c.product_one _ zero).trans (tot zero).symm
  simp only [mul_pow, Finset.prod_mul_distrib, base, Finset.prod_pow_eq_pow_sum]
  change Real.exp _ ^ c.totalDim * D = Y
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast zero),
    Real.exp_log (div_pos py pd), div_mul_cancel₀ _ pd.ne']

/-- Specify price and rank unit data independently. -/
lemma PitchRange.play (h : c.PitchRange p l w) (pp : 0 < p)
    (tot : c.totalDim = 0 → D = 1)
    (pd : 0 < D) : ∃ z t, c.Played p l w D z t := by
  obtain ⟨t, ht⟩ : ∃ t, c.Witnesses p l w t := by
    obtain ⟨_, H⟩ := (split_of_compact pp (K := {w}) (l := l) isCompact_singleton
      (by simpa only [Set.mem_singleton_iff, forall_eq] using h)).exists
    exact ⟨_, (H w rfl).toWitnesses⟩
  -- Scale lengths uniformly
  let D' := ∏ i, c.len t (c.onset i) ^ c.dim i
  have pd' : 0 < D' := c.product_pos _ fun _ ↦ Real.exp_pos _
  let a := c.zoom D' D
  have pa : 0 < a := Real.exp_pos _
  let s j := Real.log a + t j
  have L : c.len s = a • c.len t := by ext; simp [len, s, Real.exp_add, Real.exp_log pa]
  refine ⟨a⁻¹, s, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, inv_pos.mpr pa, ?_, ?_⟩
  · intro i j k jk
    exact add_lt_add_right (ht.strict.basic.mono i jk) _
  · simpa [s, time] using ht.strict.basic.band_lt
  · simpa [s, time] using ht.strict.basic.aux
  · exact ht.strict.pairwise.imp fun h j k ↦ add_lt_add_right (h j k) _
  · simpa [Spread, s, time] using ht.spread
  · rw [L, map_smul, inv_smul_smul₀ pa.ne', ht.span]
  · rw [L]
    exact zoomed pd' pd tot rfl

section Nudge
omit [Fintype Leg]

/-- Wiggle late clocks. -/
private def nudge (y : c.Panel → ℝ) : c.Jump → ℝ
  | ⟨.inl i, j⟩ => if j = (c.onsetLeg i).rev then y (.inl i) else 0
  | ⟨.inr i, j⟩ => if j = (1 : Fin 2) then y (.inr i) else 0

private lemma nudge_zero : nudge (c := c) 0 = 0 := by
  ext ⟨i|i, j⟩ <;> simp [nudge]

private lemma continuous_nudge : Continuous (nudge (c := c)) := by
  rw [continuous_pi_iff]
  rintro ⟨i|i, j⟩ <;> simp only [nudge] <;> split_ifs <;> fun_prop

private lemma nudge_span (two : ∀ i, c.onsetLeg i ≠ (c.onsetLeg i).rev)
    (y : c.Panel → ℝ) : c.span (nudge y) = y := by
  ext (i|i) <;> simp [nudge, onset, onsetIdx, two]

private lemma nudge_onset (two : ∀ i, c.onsetLeg i ≠ (c.onsetLeg i).rev)
    (y : c.Panel → ℝ) (i) : nudge y (c.onset i) = 0 := by
  cases i <;> simp [nudge, onset, onsetIdx, two]

end Nudge

/-- Follow any converging prices and units near a given actuator, keeping width fixed.

In our hardware onset and reverse are distinct (indices 1 and 3). -/
lemma Played.path (h : c.Played p l w D z t)
    (two : ∀ i, c.onsetLeg i ≠ (c.onsetLeg i).rev) :
    ∃ f : ((c.Panel → ℝ) × ℝ) → c.Color,
      f (w, D) = t ∧ ContinuousAt f (w, D) ∧
      ∀ᶠ u in 𝓝 (w, D), (c.totalDim = 0 → u.2 = 1) → c.Played p l u.1 u.2 z (f u) := by
  have pd : 0 < D := by rw [← h.base]; exact c.product_pos _ fun _ ↦ Real.exp_pos _
  have zw := h.width.ne'
  -- Adjust scale then nudge just the late clock
  let L (u : (c.Panel → ℝ) × ℝ) := c.zoom D u.2 • c.len t +
    nudge (z⁻¹ • (u.1 - c.zoom D u.2 • w))
  have L₀ : L (w, D) = c.len t := by simp [L, zoom, pd.ne', nudge_zero]
  have Lp j : 0 < L (w, D) j := by rw [L₀]; exact Real.exp_pos _
  have Lc : ContinuousAt L (w, D) := by
    have cz : ContinuousAt (fun u ↦ c.zoom D u.2) (w, D) := by
      unfold zoom
      fun_prop (disch := exact (div_pos pd pd).ne')
    exact (cz.smul continuousAt_const).add (continuous_nudge.continuousAt.comp (by fun_prop))
  let f u j := Real.log (L u j)
  have f₀ : f (w, D) = t := by ext; simp [f, L₀, len]
  have fc : ContinuousAt f (w, D) := continuousAt_pi.mpr fun j ↦
    ((continuous_apply j).continuousAt.comp Lc).log (Lp j).ne'
  refine ⟨f, f₀, fc, ?_⟩
  have tend : Tendsto f (𝓝 (w, D)) (𝓝 t) := by simpa only [ContinuousAt, f₀] using fc
  have ok : ∀ᶠ u in 𝓝 (w, D), ∀ j, 0 < L u j :=
    eventually_all.mpr fun j ↦ ((continuous_apply j).continuousAt.comp Lc).eventually
      (lt_mem_nhds (Lp j))
  filter_upwards [tend.eventually h.strict.eventually, tend.eventually h.spread.eventually,
    ok, continuousAt_snd.eventually (lt_mem_nhds pd)] with u h₁ h₂ pos py tot
  have lf : c.len (f u) = L u := funext fun j ↦ Real.exp_log (pos j)
  refine ⟨h₁, h₂, h.width, ?_, ?_⟩
  · rw [lf, map_add, nudge_span two, map_smul, smul_add,
      smul_inv_smul₀ zw, smul_comm z, h.fee]
    abel
  · rw [lf]
    simp only [L, Pi.add_apply, nudge_onset two, add_zero]
    exact zoomed pd py tot h.base

section Weighted

omit [Fintype Leg]

lemma pitch_weighted {J : Leg → Type*} [∀ i, Fintype (J i)]
    (b h : ∀ i, J i → ℝ) (x B : ℝ)
    (hn : ∀ i j, 0 ≤ b i j)
    (bs : ∀ i, ∑ j, b i j = B) (bp : 0 < B) (xp : 0 < x)
    (hp : ∀ i j, 0 < h i j)
    (hpw : l.Pairwise fun i i' ↦ ∀ j k, h i j < h i' k)
    (spr : ∀ i i' j k, h i j < p * h i' k)
    (price : ∀ i, w (.inl i) = x * ∑ j, b i j * h i j)
    (aux : ∀ i, 0 < w (.inr i)) : c.PitchRange p l w := by
  have money i : ∃ j, 0 < b i j := by
    by_contra! bad
    exact bp.not_ge (by rw [← bs i]; apply Finset.sum_nonpos; exact fun j _ ↦ bad j)
  have mono i (f g : J i → ℝ) (lt : ∀ j, f j < g j) :
      ∑ j, b i j * f j < ∑ j, b i j * g j := by
    obtain ⟨j, hj⟩ := money i
    exact Finset.sum_lt_sum (fun j _ ↦
      mul_le_mul_of_nonneg_left (lt j).le (hn i j))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt j) hj⟩
  have cmp i i' (a : ℝ) (lt : ∀ j k, h i j < a * h i' k) :
      w (.inl i) < a * w (.inl i') := by
    have : Nonempty (J i) := (money i).nonempty
    obtain ⟨j, -, top⟩ := Finset.exists_max_image Finset.univ (h i) Finset.univ_nonempty
    rw [price, price, mul_left_comm a x]
    apply mul_lt_mul_of_pos_left _ xp
    calc
      _ ≤ ∑ k, b i k * h i j :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (top k hk) (hn i k)
      _ = ∑ k, b i' k * h i j := by rw [← Finset.sum_mul, bs, ← Finset.sum_mul, bs]
      _ < ∑ k, b i' k * (a * h i' k) := mono _ _ _ (lt j)
      _ = _ := by simp only [mul_left_comm a, Finset.mul_sum]
  refine ⟨?_, hpw.imp ?_, fun i i' ↦ cmp i i' _ (spr i i')⟩
  · rintro (i|i)
    · rw [price]
      exact mul_pos xp (by simpa using mono i (fun _ ↦ 0) _ (hp i))
    · exact aux i
  · intro i i' e
    simpa using cmp i i' 1 (by simpa using e)

end Weighted

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
