module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearBound
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates
public import OAI.Analysis.TensorNorm
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows
import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy

/-!
# Finite shear lemma

Lengthening a band of digits, padded out with cold below and hot above,
maintains shear displacement bounds for rounded matrix shears. In m wires
for a contraction, the loss is $O(T\sqrt{m})$ independent of band widths.
This uniformity in m is important to us for Maxwell lifting.

Peel gives the estimate against a spliced destination. Here we also peel
the source, splitting the control vector expression across bands.
The rounding errors are handled with entropy bounds in L².
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit
open scoped Matrix Matrix.Norms.L2Operator

namespace Microstates.FiniteShear

private theorem snd {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (x : A X) (y : A Y) (z : A Z) (f : Y → Z) :
    displacement (fun i => f i.2) (x ⊠ y) z = displacement f y z := by
  have h : (shear (fun i => f i.2) ⨟ assocG : (X ◇ Y) ◇ Z ⇝ X ◇ Y ◇ Z) =
      assocG ⨟ idG ⨷ shear f :=
    Equiv.ext fun _ => rfl
  unfold displacement
  rw [← dist_run assocG, ← run_seq, h, run_seq, run_assoc, run_par, run_id, dist_pack_left]

private theorem fst {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (x : A X) (y : A Y) (z : A Z) (f : X → Z) :
    displacement (fun i => f i.1) (x ⊠ y) z = displacement f x z := by
  rw [← run_swap y x, displacement_run_source]
  exact snd ..

variable {α : Type} {p q r n : ℕ}

private theorem rd_step (x y : ℝ) :
    Bits.rd n (x + y) =
      Bits.rd n x + Bits.rd n y + Bits.rd n (Int.fract x + Int.fract y) := by
  conv_lhs => rw [← Int.floor_add_fract x, ← Int.floor_add_fract y, add_add_add_comm]
  simp [Bits.rd, ← Int.cast_add]

private def grain (x : α → ℂ) : α → ℂ := fun i =>
  ⟨Int.fract (x i).re, Int.fract (x i).im⟩

private theorem rd_grain (x y : α → ℂ) :
    ComplexDigits.rd n (x + y) =
      ComplexDigits.rd n x + ComplexDigits.rd n y + ComplexDigits.rd n (grain x + grain y) :=
  funext fun _ => Prod.ext (rd_step ..) (rd_step ..)

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

private theorem h_rd {X : Type} [Alphabet X] (n : ℕ) (f : X → ℂ) :
    shannon (fun i => Line.rd n (f i)) ≤ 8 + (unif X).avg (fun i => ‖f i‖ ^ 2) := by
  have h := PhaseTest.H_cell (unif X) f 2 (R := 1) le_rfl
  norm_num [PhaseTest.cell] at h
  exact le_trans (shannon_mono (.of_comp
    (g := fun i : ℤ × ℤ => ((↑i.1, ↑i.2) : Line n)))) h

variable [Fintype α]

private theorem h_read {X : Type} [Alphabet X] (n : ℕ) (f : X → α → ℂ)
    (hf : ∀ i, ∑ a, ‖f i a‖ ^ 2 ≤ 16 * Nat.card α) :
    shannon (fun i => ComplexDigits.rd n (f i)) ≤ 2 * (16 * Nat.card α) := by
  refine ((unif X).H_pi_le _).trans
    ((Finset.sum_le_sum (fun a _ => h_rd n (fun i => f i a))).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Law.avg_sum _ _ (fun i a => ‖f i a‖ ^ 2), ← Nat.card_eq_fintype_card]
  refine (add_le_add (le_refl _) ((unif X).avg_le fun i _ => hf i)).trans ?_
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.card α)]

private theorem sq_small (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 4) :
    ∑ a, ‖v a‖ ^ 2 ≤ 16 * Nat.card α := by
  refine (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hv a) 2)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

private theorem norm_rect (z : ℂ) (hr : z.re ∈ Set.Ico 0 1) (hi : z.im ∈ Set.Ico 0 1) :
    ‖z‖ ≤ 2 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by
    rw [abs_of_nonneg hr.1, abs_of_nonneg hi.1]
    linarith [hr.2, hi.2])

omit [Fintype α] in
private theorem grain_small (x : α → ℂ) (a : α) : ‖grain x a‖ ≤ 2 :=
  norm_rect _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

variable (d : Microstates) [StateSpace.Facts]

private theorem price {X : Type} [Alphabet X] {x : d.A X} {y : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Upper d.hi y)
    (f : X → α → ℂ) (hf : ∀ i, ∑ a, ‖f i a‖ ^ 2 ≤ 16 * Nat.card α) :
    displacement (fun i => ComplexDigits.rd n (f i)) x y ≤
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  refine (d.disp_bound hx hy _ _ (h_read n f hf)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]
  rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

private theorem price_sum {X Y : Type} [Alphabet X] [Alphabet Y]
    {x : d.A X} {y : d.A Y} {z : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z)
    (f : X → α → ℂ) (g : Y → α → ℂ) :
    displacement (fun i => ComplexDigits.rd n (f i.1 + g i.2)) (x ⊠ y) z ≤
      displacement (fun i => ComplexDigits.rd n (f i)) x z +
      displacement (fun i => ComplexDigits.rd n (g i)) y z +
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  rw [funext (fun i : X × Y => rd_grain (f i.1) (g i.2))]
  refine (displacement_add ..).trans (add_le_add ((displacement_add ..).trans ?_)
    (price d (hx.pack hy) hz _ ?_))
  · rw [← fst x y z, ← snd x y z]
  · intro i
    exact sq_small _ fun a => (norm_add_le ..).trans
      ((add_le_add (grain_small ..) (grain_small ..)).trans (by norm_num))

omit [StateSpace.Facts] [Fintype α] in
private theorem value_pair (h : n = p + q) (x : ComplexDigits p α) (y : ComplexDigits q α) :
    ComplexDigits.value ((ComplexDigits.chart p q h α).symm (x,y)) =
      ComplexDigits.value x + (2 ^ p : ℝ) • ComplexDigits.value y := by
  funext a
  apply Complex.ext
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul,
      ComplexDigits.value, Line.value_re]
    exact_mod_cast Bits.chart_symm_val p q h ((x a).1, (y a).1)
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul,
      ComplexDigits.value, Line.value_im]
    exact_mod_cast Bits.chart_symm_val p q h ((x a).2, (y a).2)

variable (g : Matrix α α ℂ)

/-- Rounded shear cost with distinct source/target widths and a scalar. -/
private def fare (c : ℝ) (x : d.A (ComplexDigits p α)) (y : d.A (ComplexDigits q α)) : ℝ :=
  displacement (fun i => ComplexDigits.rd q (g *ᵥ (c • ComplexDigits.value i))) x y

private theorem fare_source (h : r = p + q) (c : ℝ) {x : d.A (ComplexDigits p α)}
    {y : d.A (ComplexDigits q α)} {z : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z) :
    fare d g c (d.splice h x y) z ≤
      fare d g c x z + fare d g (c * 2 ^ p) y z +
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  unfold fare splice
  rw [displacement_run_source]
  have hv (i : ComplexDigits p α × ComplexDigits q α) := value_pair h i.1 i.2
  simp only [Prod.mk.eta] at hv
  simp_rw [hv, smul_add, smul_smul, Matrix.mulVec_add]
  exact price_sum d hx hy hz (fun i => g *ᵥ (c • ComplexDigits.value i))
    (fun i => g *ᵥ ((c * 2 ^ p) • ComplexDigits.value i))

private theorem fare_hot (c : ℝ) {y : d.A (ComplexDigits q α)} (hy : Upper d.hi y) :
    fare d g c (d.hot (ComplexDigits p α)) y = 0 :=
  d.free (lower_anchor d.A _) hy _

omit [StateSpace.Facts] in
private theorem fare_cut (h : p + q ≤ n)
    (x : d.A (ComplexDigits n α)) (y : d.A (ComplexDigits q α)) :
    displacement (fun i => ComplexDigits.cut p q (ComplexDigits.round g i)) x y =
      fare d g (2 ^ p)⁻¹ x y := by
  unfold fare ComplexDigits.round
  congr 1
  funext i a
  simp only [ComplexDigits.cut, ComplexDigits.rd, Line.cut_rd h, Matrix.mulVec_smul, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
    div_eq_inv_mul]

omit [StateSpace.Facts] in
private theorem fare_one (x y : d.A (ComplexDigits p α)) :
    fare d g 1 x y = displacement (ComplexDigits.round g) x y := by
  simp only [fare, one_smul]
  rfl

variable [DecidableEq α]

private theorem fare_small (hg : ‖g‖ ≤ 1)
    {x : d.A (ComplexDigits p α)} {y : d.A (ComplexDigits q α)}
    (hx : Lower d.lo x) (hy : Upper d.hi y) :
    fare d g (2 ^ p)⁻¹ x y ≤ 24 * (d.hi - d.lo) * √(Nat.card α) := by
  apply price d hx hy
  intro i
  refine ((Matrix.l2_opNorm_le_iff_sq zero_le_one).mp hg _).trans ?_
  rw [one_pow, one_mul]
  refine sq_small _ fun a => ?_
  change ‖((2 ^ p : ℝ)⁻¹) • (i a).value‖ ≤ _
  rw [← Line.frac_eq]
  exact (norm_rect _ (Bits.frac_mem _) (Bits.frac_mem _)).trans (by norm_num)

theorem bound (hg : ‖g‖ ≤ 1)
    (h : n = p + r + q) {x y : d.A (ComplexDigits r α)}
    (hx : Lower d.lo x) (hy : d.Capped y) :
    displacement (ComplexDigits.round g) (d.extendDigits p q h x) (d.extendDigits p q h y) ≤
      displacement (ComplexDigits.round g) x y + 132 * (d.hi - d.lo) * √(Nat.card α) := by
  refine (d.displacement_extendDigits (d.lower_extendDigits h hx) hy h _).trans ?_
  have l := d.caps_cold (ComplexDigits p α)
  have u := d.caps_hot (ComplexDigits q α)
  have l' : Lower _ _ := d.lower_splice rfl l.lower hx
  rw [fare_cut d g (show p+r ≤ n by omega), fare_cut d g (show p+r+q ≤ n by omega)]
  refine le_trans (add_le_add (add_le_add
    (fare_source d g h _ l' u.lower hy.upper)
    (fare_source d g h _ l' u.lower u.upper)) le_rfl) ?_
  rw [fare_hot d g _ hy.upper, fare_hot d g _ u.upper, add_zero, add_zero]
  refine le_trans (add_le_add (add_le_add
    (add_le_add (fare_source d g rfl _ l.lower hx hy.upper) le_rfl)
    (add_le_add (fare_small d g hg l' u.upper) le_rfl)) le_rfl) ?_
  rw [inv_mul_cancel₀ (by positivity), fare_one]
  linear_combination fare_small d g hg l.lower hy.upper

end Microstates.FiniteShear

end OAI.NumberTheory.Transcendence.Schanuel
