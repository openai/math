module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed.Sample
import Mathlib.MeasureTheory.Integral.IntegrableOn
/-!
# Rounding cell masses
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed

open MeasureTheory
open scoped BigOperators
open Real (exp)

variable {ι : Type} [Fintype ι]
variable {D : Seed ι} {r : ℝ}

/-- Approximate a subprobability vector. Leftover samples become zero.
Estimate against any test centered at zero. -/
theorem round {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) (g : I → ι → ℝ) {R : ℝ} (hR : 0 ≤ R) (hg : ∀ i, ‖g i‖ ≤ R)
    (V : Type) [Fintype V] [Nonempty V] :
    ∃ v : V → ι → ℝ, (∀ i, ‖v i‖ ≤ R) ∧
      ∀ {K φ}, Test K φ → φ 0 = 0 →
        |(𝔼 i, φ (v i)) - ∑ i, φ (g i) * p i| ≤ K * (Fintype.card I * R / Fintype.card V) := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  let k (i : I) := ⌊p i * n⌋₊
  have hk i : (k i : ℝ) ≤ p i * n := Nat.floor_le (mul_nonneg (hp i) hn.le)
  let m := Fintype.card V - ∑ i, k i
  let e : V ≃ (Σ i, Fin (k i)) ⊕ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply (Nat.add_sub_of_le ?_).symm
    have : ∑ i, (k i : ℝ) ≤ n := by
      apply (Finset.sum_le_sum fun i _ => hk i).trans
      rw [←Finset.sum_mul]
      exact mul_le_of_le_one_left hn.le hs
    dsimp [n] at this
    exact_mod_cast this)
  let w : ((Σ i, Fin (k i)) ⊕ Fin m) → ι → ℝ := Sum.elim (fun i => g i.1) (fun _ => 0)
  refine ⟨fun i => w (e i), fun i => ?_, fun {K φ} hf h0 => ?_⟩
  · dsimp only
    rcases e i with a | b
    · exact hg _
    simpa [w]
  rw [Finset.expect_eq_sum_div_card, e.sum_comp (fun j => φ (w j)), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [w, Sum.elim_inl, Sum.elim_inr, h0, Finset.sum_const, smul_zero,
    add_zero, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_div, ←Finset.sum_sub_distrib]
  have hK := hf.nonneg
  apply (Finset.abs_sum_le_sum_abs ..).trans
  trans ∑ _ : I, K * R * (1 / n)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_sub_comm]
    change |_ - _ / n| ≤ _
    rw [mul_comm (k i : ℝ), mul_div_assoc, ←mul_sub, abs_mul]
    gcongr
    · simpa [h0] using (hf.abs_le (g i) 0).trans
        (mul_le_mul_of_nonneg_left (by simpa using hg i : ‖g i - 0‖ ≤ R) hK)
    · rw [←mul_div_cancel_right₀ (p i) hn.ne', ←sub_div, abs_div, abs_of_pos hn,
        abs_of_nonneg (sub_nonneg.mpr (hk i))]
      gcongr
      exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [n]
    exact le_of_eq (by ring)

theorem cells {I : Type} [Fintype I] (μ : D.Pad r) (g : I → ι → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (cover : ∀ x, τ * exp (D.c * √‖x‖) < 1 → ∃ i, ‖x - g i‖ ≤ τ) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1 ∧
      ∀ {K φ}, Test K φ → φ 0 = 0 →
        |μ.test φ - ∑ i, φ (g i) * p i| ≤ K * (τ * D.M) := by
  let := LinearOrder.lift' _ (Fintype.equivFin I).injective
  classical
  let s i := {x | ‖x - g i‖ ≤ τ}
  let A i := s i ∩ ⋂ j < i, (s j)ᶜ
  have hs i : MeasurableSet (s i) :=
    measurableSet_le (by fun_prop) measurable_const
  have hA i : MeasurableSet (A i) := (hs i).inter
    (.iInter fun j => .iInter fun _ => (hs j).compl)
  let m i := (A i).indicator μ.g
  have hm i : Integrable (m i) := μ.integrable.indicator (hA i)
  have point x : (1 ≤ τ * exp (D.c * √‖x‖) ∧ ∀ i, m i x = 0) ∨
      ∃ i, ‖x - g i‖ ≤ τ ∧ m i x = μ.g x ∧ ∀ j, j ≠ i → m j x = 0 := by
    let t := {i | x ∈ s i}
    by_cases ht : t.Nonempty
    · let i := wellFounded_lt.min t ht
      have hi := wellFounded_lt.min_mem t ht
      right
      refine ⟨i, hi, Set.indicator_of_mem (s := A i) ⟨hi, ?_⟩ _, ?_⟩
      · exact Set.mem_iInter₂.mpr fun j hj hjx => wellFounded_lt.not_lt_min t hjx hj
      intro j hji
      apply Set.indicator_of_notMem
      intro hj
      rcases lt_or_gt_of_ne hji with h|h
      · exact wellFounded_lt.not_lt_min t hj.1 h
      · exact Set.mem_iInter₂.mp hj.2 i h hi
    left
    exact ⟨le_of_not_gt fun h => ht (cover x h),
      fun i => Set.indicator_of_notMem (s := A i) (fun h => ht ⟨i,h.1⟩) _⟩
  refine ⟨fun i => ∫ x, m i x, fun i => integral_nonneg (Set.indicator_nonneg (fun x _ => μ.nonneg x)),
    ?_, fun {K φ} hf h0 => ?_⟩
  · rw [←integral_finsetSum _ (fun i _ => hm i), ←μ.mass]
    apply integral_mono (integrable_finsetSum _ fun i _ => hm i) μ.integrable
    intro x
    rcases point x with ⟨_,hz⟩ | ⟨i,_,hi,hz⟩
    · simpa [hz] using μ.nonneg x
    dsimp only
    rw [Fintype.sum_eq_single i (fun j hj => hz j hj), hi]
  have hK := hf.nonneg
  have hint i := (hm i).const_mul (φ (g i))
  simp only [Pad.test, ←integral_const_mul]
  rw [←integral_finsetSum _ (fun i _ => hint i),
    ←integral_sub (μ.integrable_test hf) (integrable_finsetSum _ (fun i _ => hint i)),
    ←Real.norm_eq_abs, M, ←integral_const_mul, ←integral_const_mul]
  apply norm_integral_le_of_norm_le ((D.env_integrable.const_mul τ).const_mul K)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  have hn := μ.nonneg x
  rcases point x with ⟨h,hz⟩ | ⟨i,h,hi,hz⟩
  · simp only [hz, mul_zero, Finset.sum_const_zero, sub_zero, abs_mul, abs_of_nonneg hn]
    trans (K * ‖x‖) * μ.g x
    · gcongr
      simpa [h0] using hf.abs_le x 0
    trans (K * (1+‖x‖)) * ((2 * D.f x) * (τ * exp (D.c * √‖x‖)))
    · gcongr
      · linarith
      · exact (le_mul_of_one_le_right hn h).trans
          (mul_le_mul_of_nonneg_right (μ.le_twice x) (by positivity))
    exact le_of_eq (by unfold env; ring)
  rw [Fintype.sum_eq_single i, hi, ←sub_mul, abs_mul, abs_of_nonneg hn, ←mul_assoc K]
  · gcongr
    · exact (hf.abs_le ..).trans (mul_le_mul_of_nonneg_left h hK)
    · exact (le_mul_of_one_le_left hn (le_add_of_nonneg_right (norm_nonneg x))).trans (μ.le_env x)
  exact fun j hj => by rw [hz j hj, mul_zero]

theorem quantize {I : Type} [Fintype I] (μ : D.Pad r) (g : I → ι → ℝ)
    {R τ : ℝ} (hR : 0 ≤ R) (hg : ∀ i, ‖g i‖ ≤ R) (hτ : 0 ≤ τ)
    (cover : ∀ x, τ * exp (D.c * √‖x‖) < 1 → ∃ i, ‖x - g i‖ ≤ τ)
    (V : Type) [Fintype V] [Nonempty V] {δ : ℝ} (hδ : 0 ≤ δ)
    (budget : τ * D.M + Fintype.card I * R / Fintype.card V ≤ δ) :
    ∃ v : V → ι → ℝ, Sample μ v δ ∧ ∀ i, ‖v i‖ ≤ R := by
  obtain ⟨p,hp,hs,h⟩ := cells μ g hτ cover
  obtain ⟨v,hv,hh⟩ := round p hp hs g hR hg V
  refine ⟨v, .of_bound hδ (fun {K φ} hf => ?_), hv⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left budget hf.nonneg)
  let ψ x := φ x - φ 0
  have ht : Test K ψ := ⟨hf.nonneg, by simpa [ψ] using hf.bound⟩
  have h0 : ψ 0 = 0 := sub_self _
  have eq : (𝔼 i, φ (v i)) - μ.test φ = (𝔼 i, ψ (v i)) - μ.test ψ := by
    rw [μ.test_sub_const hf]
    simp only [ψ, Finset.expect_sub_distrib, Fintype.expect_const, sub_sub_sub_cancel_right]
  rw [eq, abs_sub_comm, mul_add]
  exact (abs_sub_le ..).trans (add_le_add (h ht h0)
    ((abs_sub_comm ..).trans_le (hh ht h0)))


theorem gridSample (μ : D.Pad r) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ)
    (tail : 1 ≤ τ * exp (D.c * √R))
    (V : Type) [Fintype V] [Nonempty V] {δ : ℝ} (hδ : 0 ≤ δ)
    (budget : τ * D.M + (2*R/τ + 1)^Fintype.card ι * R / Fintype.card V ≤ δ) :
    ∃ v : V → ι → ℝ, Sample μ v δ ∧ ∀ i, ‖v i‖ ≤ R := by
  classical
  let n := ⌊2*R/τ⌋₊ + 1
  have hn : (n : ℝ) ≤ 2*R/τ + 1 := by
    simpa [n] using (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2*R/τ)) 1)
  let g (i : ι → Fin n) (a : ι) := (i a).val * τ - R
  apply quantize μ g hR _ hτ.le _ V hδ
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply le_trans _ budget
    gcongr
  · intro i
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro a
    have : ((i a).val : ℝ) * τ ≤ 2*R :=
      (le_div_iff₀ hτ).mp ((Nat.le_floor_iff (by positivity)).mp
        (Nat.lt_succ_iff.mp (i a).isLt))
    rw [Real.norm_eq_abs, abs_le]
    unfold g
    constructor
    · exact neg_le_sub_iff_le_add.mpr (by simp; positivity)
    · linarith
  intro x hx
  have h : ‖x‖ ≤ R := by
    by_contra! h'
    apply hx.not_ge
    have hc := D.c_pos
    apply tail.trans
    gcongr
  have hx' a : |x a| ≤ R := (norm_le_pi_norm x a).trans h
  refine ⟨fun a => ⟨⌊(x a + R)/τ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ?_)⟩,
    (pi_norm_le_iff_of_nonneg hτ.le).mpr (fun a => ?_)⟩
  · gcongr
    linarith [(abs_le.mp (hx' a)).2]
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  dsimp [g]
  have ha : 0 ≤ x a + R := by linarith [(abs_le.mp (hx' a)).1]
  have hp := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity : 0 ≤ (x a + R)/τ))
  have hq := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((x a + R)/τ))
  constructor <;> linarith

theorem exists_samples (D : Seed ι) :
    ∃ C₀ : ℝ, ∀ {C : ℝ}, C₀ ≤ C → ∀ {r : ℝ} (μ : D.Pad r) (V : Type) [Finite V] {L : ℝ},
      1 ≤ L → exp (C*L) ≤ Nat.card V →
      ∃ v : V → ι → ℝ, Sample μ v (exp (-L)) ∧ ∀ i, ‖v i‖ ≤ C * L^2 := by
  let B := 2*|D.M| + 1
  let A := (B / D.c)^2
  let Z := 2 + (A+2) + B
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 < B := by unfold B; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨2 + Fintype.card ι * Z + (A+2), ?_⟩
  intro C hC r μ V _ L hL big
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at big
  have hV := (Real.exp_pos _).trans_le big
  let : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hV)
  have hL' := zero_lt_one.trans_le hL
  let R := A * L^2
  let τ := exp (-(B*L))
  have hR : 0 ≤ R := by unfold R; positivity
  have hτ := Real.exp_pos (-(B*L))
  have hc := D.c_pos
  have tail : 1 ≤ τ * exp (D.c * √R) := by
    unfold τ R A
    rw [←mul_pow, Real.sqrt_sq (by positivity), ←mul_assoc, mul_div_cancel₀ _ hc.ne',
      ←Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hR' : R ≤ exp ((A+2)*L) := by
    rw [add_mul, two_mul, Real.exp_add, Real.exp_add, ←sq]
    unfold R
    gcongr
    · exact (le_mul_of_one_le_right hA hL).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
    · linarith [Real.add_one_le_exp L]
  have count : 2*R/τ + 1 ≤ exp (Z*L) := by
    unfold τ
    rw [Real.exp_neg, div_inv_eq_mul, mul_assoc]
    trans 3 * exp ((A+2)*L + B*L)
    · have hh : 1 ≤ exp ((A+2)*L + B*L) := Real.one_le_exp (by positivity)
      rw [show (3:ℝ) = 2+1 by norm_num, add_mul 2 1, one_mul, Real.exp_add ((A+2)*L)]
      gcongr
      rwa [←Real.exp_add]
    rw [show Z*L = 2*L + ((A+2)*L + B*L) by unfold Z; ring, Real.exp_add (2*L)]
    gcongr
    linarith [Real.add_one_le_exp (2*L)]
  suffices budget : τ * D.M + (2*R/τ + 1)^Fintype.card ι * R / Fintype.card V ≤ exp (-L) by
    obtain ⟨v,hv,hvr⟩ := gridSample μ hR hτ tail V (Real.exp_pos (-L)).le budget
    refine ⟨v, hv, fun i => (hvr i).trans ?_⟩
    have : 0 ≤ Fintype.card ι * Z := by positivity
    unfold R
    gcongr
    linarith
  rw [←add_halves (exp (-L))]
  apply add_le_add
  · unfold τ
    rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity),
      ←Real.exp_add]
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2*|D.M|) hL
    apply (Real.add_one_le_exp _).trans'
    unfold B
    linarith [le_abs_self D.M]
  rw [div_le_div_iff₀ hV (by norm_num)]
  calc
    _ ≤ exp (Z*L)^Fintype.card ι * exp ((A+2)*L) * exp L := by
      gcongr
      linarith [Real.add_one_le_exp L]
    _ = exp (-L) * exp ((2 + Fintype.card ι * Z + (A+2))*L) := by
      rw [←Real.exp_nat_mul, ←Real.exp_add, ←Real.exp_add, ←Real.exp_add]
      congr 1
      ring
    _ ≤ exp (-L) * exp (C*L) := by gcongr
    _ ≤ _ := by gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed
