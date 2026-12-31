module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.FrameAPI
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix

/-!
# Direction palettes from compact sets of bases

One palette works throughout an entire macroband. We discretize at a
macroband-balanced normalization to suppress exponential factors in the
palette size. We discretize basis tuples of actual reader directions
(not their intended directions), so the palette resolution need not be
tied to the mesh. Only conditioning has to survive the reader-direction
perturbation.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Matrix Real
open scoped Matrix.Norms.Elementwise

private lemma grid (D ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ b : ℕ, 0 < b → ∃ p : Fin (L*b) → ℝ,
      ∀ x : ℝ, |x| ≤ D → ∃ i, |x - p i| ≤ ε / b := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 (2*D / ε))
  have hL' : 2*D < L * ε := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hL)
  have hL0 : (0 : ℝ) < L := (le_max_left ..).trans_lt hL
  refine ⟨L, by exact_mod_cast hL0, fun b hb => ?_⟩
  set δ := ε / b
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨fun i => i.1 * δ - D, fun x hx => ?_⟩
  rw [abs_le] at hx
  let i := ⌊(x+D)/δ⌋₊
  have hi : (i:ℝ)*δ ≤ x+D :=
    (le_div_iff₀ hδ).mp (Nat.floor_le <| div_nonneg (by linarith) hδ.le)

  have hi' : x+D < (i+1:ℝ)*δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hi0 : (i:ℝ) < (L:ℝ)*b := by
    apply (mul_lt_mul_iff_left₀ hδ).mp
    have : (L:ℝ)*b*δ = L*ε := by
      have : (b:ℝ) ≠ 0 := by positivity
      unfold δ
      field_simp
    linarith
  exact ⟨⟨i, by exact_mod_cast hi0⟩, abs_le.mpr (by dsimp; constructor <;> linarith)⟩

variable {α : Type} [Fintype α] [DecidableEq α]

private lemma compact_condition (K : Set (Matrix α α ℝ))
    (hK : IsCompact K) (hn : ∀ x ∈ K, x.det ≠ 0) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
      ∀ x ∈ Metric.cthickening δ K, x.det ≠ 0 ∧ ‖x‖ ≤ D ∧ ‖x⁻¹‖ ≤ D := by
  have hop : IsOpen {x : Matrix α α ℝ | x.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨δ,hδ,h⟩ := hK.exists_cthickening_subset_open hop (fun x => hn x)
  have hc : IsCompact (Metric.cthickening δ K) := hK.cthickening
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨D',hD'⟩ := hc.exists_bound_of_continuousOn (f := fun x => x⁻¹) (by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (h hx))
  exact ⟨δ,max 1 (max D D'),hδ,le_max_left ..,fun x hx =>
    ⟨h hx,le_max_of_le_right (le_max_of_le_left (hD x hx)),le_max_of_le_right (le_max_of_le_right (hD' x hx))⟩⟩

private lemma normalize (D : ℝ) (hD : 1 ≤ D) (x y : Matrix α α ℝ) (hy : y.det ≠ 0)
    (hy' : ‖y⁻¹‖ ≤ D) {b : ℕ} (hb : 0 < b)
    (hd : dist x y ≤ (1 / (2 * D * (Fintype.card α + 1))) / b) :
    ∀ i j, |(y⁻¹ * x - 1) i j| * b ≤ 1/2 := by
  rw [show y⁻¹ * x - 1 = y⁻¹ * (x-y) by
    rw [mul_sub, nonsing_inv_mul y (isUnit_iff_ne_zero.mpr hy)]]

  intro i j
  rw [Matrix.mul_apply]
  have hb' : (0:ℝ) < b := by positivity
  apply (le_div_iff₀ hb').mp
  rw [← Real.norm_eq_abs]
  set C : ℝ := Fintype.card α + 1
  calc
    _ ≤ ∑ _k : α, D * (1 / (2 * D * C) / b) := by
      apply norm_sum_le_of_le
      intro k _
      refine (norm_mul_le _ _).trans (mul_le_mul
        ((Matrix.norm_entry_le_entrywise_sup_norm _).trans hy')
        ((Matrix.norm_entry_le_entrywise_sup_norm _).trans ?_) (norm_nonneg _) (by linarith))
      rwa [← dist_eq_norm]
    _ = Fintype.card α * (D * (1 / (2 * D * C) / b)) := by simp
    _ ≤ 1 / 2 / b := by
      have hD' : 0 < D := by linarith
      have hC : 0 < C := by unfold C; positivity
      field_simp
      unfold C
      linarith


private lemma matrixGrid (D ε : ℝ) (hε : 0 < ε) (S : Matrix α α ℝ → Prop)
    (h1 : S 1) (hS : ∀ x, S x → ‖x‖ ≤ D) :
    ∃ L : ℕ, 0 < L ∧ ∀ b : ℕ, 0 < b →
      ∃ W : (α → α → Fin (L*b)) → Matrix α α ℝ, (∀ c, S (W c)) ∧
        ∀ x, S x → ∃ c, dist x (W c) ≤ ε / b := by
  obtain ⟨L,hL,h⟩ := grid D _ (half_pos hε)
  refine ⟨L,hL,fun b hb => ?_⟩
  obtain ⟨p,hp⟩ := h b hb
  let eval (c : α → α → Fin (L*b)) : Matrix α α ℝ := .of fun i j => p (c i j)
  let r := ε/2/b
  have aux (c : α → α → Fin (L*b)) :
      ∃ x, S x ∧ ((∃ y, S y ∧ dist y (eval c) ≤ r) → dist x (eval c) ≤ r) := by
    by_cases h : ∃ y, S y ∧ dist y (eval c) ≤ r
    · exact ⟨h.choose,h.choose_spec.1, fun _ => h.choose_spec.2⟩
    · exact ⟨1,h1,fun hy => (h hy).elim⟩
  choose W hW hW' using aux
  refine ⟨W,hW,fun x hx => ?_⟩
  choose c hc using fun i j => hp (x i j) (by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm x).trans (hS x hx))

  have hd : dist x (eval c) ≤ r := by
    rw [dist_eq_norm, Matrix.norm_le_iff (by unfold r; positivity)]
    intro i j
    rw [Real.norm_eq_abs]
    exact hc i j
  refine ⟨c, (dist_triangle_right x (W c) (eval c)).trans ?_⟩
  have := hW' c ⟨x,hx,hd⟩
  rw [show ε / b = r+r by unfold r; ring]
  exact add_le_add hd this

open Tile

variable {r : ℕ}

abbrev Square (r : ℕ) := Matrix (Axis r) (Axis r) ℝ

/-- A basis tuple as augmented columns. -/
@[expose] def columns (v : Axis r → Fin r → ℝ) : Square r :=
  .of fun i j => aug (v j) i

private def factor (t : ℝ) : Axis r → ℝ := fun i => Option.elim i 1 (fun _ => exp t)

private lemma factor_mul (t : ℝ) (i : Axis r) :
    factor t i * factor (-t) i = 1 := by cases i <;> simp [factor,Real.exp_neg]

private lemma factor_le (t : ℝ) (i : Axis r) :
    |factor t i| ≤ exp |t| := by
  cases i
  · simp [factor]
  · change |exp t| ≤ _
    rw [abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_exp.mpr (le_abs_self _)

/-- Balanced columns. -/
@[expose] def balanced (t : ℝ) (v : Axis r → Fin r → ℝ) : Square r :=
  columns (fun i j => exp (-t) * v i j)


private lemma balanced_eq (t : ℝ) (v : Axis r → Fin r → ℝ) :
    balanced t v = diagonal (factor (-t)) * columns v := by
  ext i j
  rw [diagonal_mul]
  cases i
  · change 1 = (1:ℝ)*1
    simp
  · rfl

private lemma diag_neg (t : ℝ) :
    (diagonal (factor t) * diagonal (factor (-t)) : Square r) = 1 := by
  rw [diagonal_mul_diagonal]
  simp [factor_mul]

private lemma diag_bound (t : ℝ) (D : ℝ) (W : Square r) (h : ‖W‖ ≤ D) (i j : Axis r) :
    |(diagonal (factor t) * W : Square r) i j| ≤ exp (D + |t|) ∧
    |(W * diagonal (factor (-t)) : Square r) i j| ≤ exp (D + |t|) := by
  have hw : |W i j| ≤ exp D := by
    rw [← Real.norm_eq_abs]
    exact ((Matrix.norm_entry_le_entrywise_sup_norm W).trans h).trans
      (by linarith [Real.add_one_le_exp D])
  rw [diagonal_mul,mul_diagonal,abs_mul,abs_mul,Real.exp_add,mul_comm |factor t i|]
  exact ⟨mul_le_mul hw (factor_le _ _) (abs_nonneg _) (Real.exp_pos _).le,
    mul_le_mul hw (by simpa using factor_le (-t) j) (abs_nonneg _) (Real.exp_pos _).le⟩


private lemma near_of_error (M : Square r) (v : Axis r → Fin r → ℝ)
    {b : ℕ} (hb : 0 < b) (h : ∀ i j, |(M * columns v - 1) i j| * b ≤ 1/2)
    (i : Axis r) : Near b i (M *ᵥ aug (v i)) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let x := M * columns v
  have hx := h i i
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at hx
  have he : |x i i - 1| ≤ 1/2 :=
    (le_mul_of_one_le_right (abs_nonneg _) hb').trans hx
  rw [abs_le] at he
  have he' : 1/2 ≤ |x i i| := by linarith [le_abs_self (x i i)]
  constructor
  · change x i i ≠ 0
    exact abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le he')
  intro j hj
  change |x j i| * _ ≤ |x i i|
  refine le_trans ?_ he'
  have := h j i
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hj, sub_zero] at this

theorem palette_of_compact (K : Set (Square r))
    (hK : IsCompact K) (hn : ∀ x ∈ K, x.det ≠ 0) :
    ∃ (δ D : ℝ) (L : ℕ), 0 < δ ∧ 1 ≤ D ∧ 0 < L ∧
      ∀ (t : ℝ) (b : ℕ), 0 < b →
        ∃ M N : (Axis r → Axis r → Fin (L*b)) → Square r,
          (∀ c, M c * N c = 1 ∧ N c * M c = 1 ∧
            (∀ i j, |M c i j| ≤ exp (D + |t|)) ∧

            ∀ i j, |N c i j| ≤ exp (D + |t|)) ∧
          ∀ v : Axis r → Fin r → ℝ, balanced t v ∈ Metric.cthickening δ K →
            (∀ i j, |v i j| ≤ exp (D + |t|)) ∧ ∃ c, ∀ i, Near b i (M c *ᵥ aug (v i)) := by
  obtain ⟨δ,D,hδ,hD,h⟩ := compact_condition K hK hn
  let ε : ℝ := 1 / (2 * D * (Fintype.card (Axis r) + 1))
  have hD' : 0 < D := by linarith
  let S (x : Square r) := x.det ≠ 0 ∧ ‖x‖ ≤ D ∧ ‖x⁻¹‖ ≤ D
  have h1 : ‖(1 : Square r)‖ ≤ D := by
    rw [Matrix.norm_le_iff hD'.le]
    intro i j
    by_cases hij : i = j
    · subst j; rwa [Matrix.one_apply_eq,norm_one]
    · simpa [Matrix.one_apply_ne hij] using hD'.le
  obtain ⟨L,hL,net⟩ := matrixGrid D ε (by unfold ε; positivity) S
    ⟨by simp,h1,by simpa using h1⟩ (fun _ hx => hx.2.1)
  refine ⟨δ,D,L,hδ,hD,hL,fun t b hb => ?_⟩
  obtain ⟨W,hW,hW'⟩ := net b hb
  refine ⟨fun c => (W c)⁻¹ * diagonal (factor (-t)), fun c => diagonal (factor t) * W c,
    fun c => ?_, fun v hv => ?_⟩

  · obtain ⟨hne,h1',h2⟩ := hW c
    have h' : (diagonal (factor t) * W c) * ((W c)⁻¹ * diagonal (factor (-t))) = 1 := by
      rw [mul_assoc, ← mul_assoc (W c), mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne),
        one_mul, diag_neg]
    exact ⟨mul_eq_one_comm.mp h',h',
      fun i j => (diag_bound _ _ _ h2 i j).2,
      fun i j => (diag_bound _ _ _ h1' i j).1⟩
  constructor
  · intro i j
    have h' := (diag_bound t _ _ (h _ hv).2.1 (.some j) i).1
    rw [balanced_eq, ← mul_assoc, diag_neg, one_mul] at h'
    exact h'
  obtain ⟨c,hc⟩ := hW' _ (h _ hv)
  refine ⟨c,near_of_error _ _ hb (fun i j => ?_)⟩
  rw [mul_assoc, ← balanced_eq]
  exact normalize D hD _ _ (hW c).1 (hW c).2.2 hb hc i j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

