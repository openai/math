module

public import OAI.NumberTheory.Langlands.Noise.Lattice.Law

/-!
# Endpoints

A grid of lifts gives enough substantial weights for diffuseness on the right.
On the left, substantial weights involve only a short list of small lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

variable {S : Setup E K} {k D n : ℕ}

open Probability.Langlands.Cov
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "A" => Word K k

namespace Params

variable (p : Params S k D n) {l : ι → ℕ} {Q : Point ι} {t : ℝ}

local notation "N" => (Fintype.card ι : ℝ)

lemma dim (h : Fintype.card ι ≤ n) : N ≤ p.B :=
  (Nat.cast_le.mpr h).trans p.h.dim

lemma total_tail (h : Fintype.card ι ≤ n) :
    Nat.card (ι → A) * Real.exp (-p.B) ≤ (p.B^6)⁻¹ := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast Nat.card_pos) h)
    (Real.exp_pos _).le) p.tail

lemma pen {y} (h : p.energy l Q t y ≤ p.B) :
    penalty Q t (S.act ∘ y) ≤ p.B :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ p.cost_nonneg ..)).trans h

lemma inactive {y} (h : p.energy l Q t y ≤ p.B) (i) :
    ‖S.off (y i)‖ ≤ p.B * p.width (l i) := by
  have : p.cost (l i) (y i) ≤ p.B :=
    le_trans (Finset.single_le_sum (f := fun i ↦ p.cost (l i) (y i))
      (fun _ _ ↦ p.cost_nonneg ..) (Finset.mem_univ i))
      ((le_add_of_nonneg_left (penalty_nonneg ..)).trans h)
  exact (div_le_iff₀ (p.width_pos _)).mp this

variable [DecidableEq ι]

lemma small (hQ : SmallPt (reach k) Q) : SmallPt (p.B^10) Q :=
  hQ.mono (p.h.reach_le.trans (le_self_pow₀ p.b1 (by decide)))

lemma active (hι : Fintype.card ι ≤ n) (hQ : SmallPt (p.B^10) Q)
    {x} (h : penalty Q t x ≤ p.B) (i) :
    ‖x i‖ ≤ p.B^12 * Real.exp t :=
  (active_le hQ h p.b1 i).trans (by
    calc
      _ ≤ p.B * (p.B^10 * (p.B * Real.exp t)) := by
        have := p.bp
        gcongr; exact p.dim hι
      _ = _ := by ring)

lemma error (hι : Fintype.card ι ≤ n) (hQ : SmallPt (p.B^10) Q)
    {x y} (h : penalty Q t x ≤ p.B)
    (he : ∀ i, ‖y i - x i‖ ≤ Real.exp t / p.B^40) :
    penalty Q t y ≤ penalty Q t x + (p.B^10)⁻¹ := by
  have hd := p.dim hι
  refine (penalty_error (u := (p.B^20)⁻¹) hQ h p.b1 he ?_).trans (add_le_add le_rfl ?_) <;>
    growth [hd, p.h.b]

lemma concentrated (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    (hQ : SmallPt (reach k) Q) (ht : |t - left k| ≤ stretch k) :
    Concentrated k (p.noise l Q t) := by
  classical
  let C := S.Cell p.d p.T
  obtain ⟨hc, hc'⟩ := p.cell_small p.d_pos
    (p.d_le.trans (le_self_pow₀ p.b1 (by decide)))
  let : Fintype C := hc.fintype
  let f (y : ι → C) (i) := S.red k (y i)
  have ex : p.B^40 * Real.exp t ≤ p.T := by
    apply le_trans _ p.h.left_max
    have := p.bp
    gcongr
    linarith [(abs_le.mp ht).2]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · refine ((p.weight l Q t).tail (Real.exp_pos _).le ?_).trans
      ((p.total_tail hι).trans (le_trans ?_ p.h.haze_le))
    · intro x hx
      by_contra! hw
      obtain ⟨y, hy, h⟩ := p.typical l Q t hw
      have hC (i) : y i ∈ C := by
        refine ⟨(hy.box i).mem, S.house_le
          ((p.active hι (p.small hQ) (p.pen h) i).trans ?_)
          ((p.inactive h i).trans ?_)⟩
        · exact (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ p.b1 (by decide)) (Real.exp_pos _).le).trans ex
        · growth [p.h.b, p.width_hi (hl i), p.h.t, p.up]
      exact hx (Finset.mem_image.mpr ⟨fun i ↦ ⟨y i,hC i⟩, Finset.mem_univ _, funext hy.red⟩)
    · growth [p.h.b]
  · apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
    rw [Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    have : (Fintype.card C : ℝ) ≤ p.v := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact_mod_cast hc'
    exact (pow_le_pow_left₀ (by positivity) this _).trans <|
      (pow_le_pow_right₀ p.h.v_one hι).trans <|
        le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) p.h.cost

private lemma energy_grid (hι : Fintype.card ι ≤ n) (l : ι → ℕ)
    (hQ : SmallPt (reach k) Q) (ht : |t - right K k| ≤ stretch k)
    (i : ι → Fin p.g × Fin p.g) :
    p.energy l Q t (p.rnd.grid ∘ i) ≤ 1 := by
  have ex : p.B + 6*p.B*p.g ≤ Real.exp t / p.B^40 :=
    (le_div_iff₀ (pow_pos p.bp _)).mpr (p.h.grid_low.trans (Real.exp_le_exp.mpr
      (by linarith [(abs_le.mp ht).1])))
  have pen : penalty Q t (S.act ∘ (p.rnd.grid ∘ i)) ≤ (p.B^10)⁻¹ := by
    have h : penalty Q t 0 ≤ p.B := by rw [penalty_zero]; exact p.bp.le
    rw [← zero_add (p.B^10)⁻¹, ← penalty_zero Q t]
    apply p.error hι (p.small hQ) h
    intro j
    rw [Pi.zero_apply, sub_zero]
    exact (p.rnd.grid_act p.bp _).trans ex
  unfold energy
  calc
    _ ≤ (p.B^10)⁻¹ + ∑ _j : ι, (p.B^10)⁻¹ := by
      refine add_le_add pen (Finset.sum_le_sum fun j _ ↦ ?_)
      have h := p.rnd.grid_off (i j)
      simp only [cost, Function.comp_apply]
      growth [h, p.h.b, p.width_lo (l j)]
    _ ≤ (1:ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← one_add_mul, ← div_eq_mul_inv, div_le_one (pow_pos p.bp _)]
      apply le_trans _ (pow_le_pow_right₀ p.b1 (by decide : 2 ≤ 10))
      nlinarith [p.h.b, p.dim hι]

lemma diffuse (hι : Fintype.card ι ≤ n) (l : ι → ℕ)
    (hQ : SmallPt (reach k) Q) (ht : |t - right K k| ≤ stretch k) :
    Diffuse k (p.noise l Q t) := by
  let w := p.weight l Q t
  let f (i : ι → Fin p.g × Fin p.g) (j) := S.red k (p.rnd.grid (i j))
  have hi : Function.Injective f := fun _ _ e ↦
    funext fun j ↦ p.grid_word_inj (congrFun e j)
  have lower : ((p.g : ℝ)^2)^Fintype.card ι * Real.exp (-1) ≤ w.total := by
    have hw (i) : Real.exp (-1) ≤ (p.weight l Q t).val (f i) := by
      rw [p.weight_lift _ _ _ (x := f i) (y := p.rnd.grid ∘ i)
        ⟨fun _ ↦ p.grid_box _, fun _ ↦ rfl, fun _ ↦ p.rnd.grid_mem ..⟩]
      exact Real.exp_le_exp.mpr (neg_le_neg (p.energy_grid hι l hQ ht i))
    simpa [Nat.card_eq_fintype_card, sq] using w.lower hi hw
  intro x
  change w.val x / w.total ≤ _
  rw [div_le_div_iff₀ w.pos (by exact_mod_cast Nat.card_pos)]
  have cost : Real.exp 1 * (p.v : ℝ)^Fintype.card ι ≤ Real.exp (budget k) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.h.v_one hι)
      (Real.exp_pos _).le) p.h.cost
  calc
    _ ≤ (Nat.card (ι → A) : ℝ) := mul_le_of_le_one_left (by positivity) (w.le x)
    _ ≤ (p.v * (p.g : ℝ)^2)^Fintype.card ι := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) p.h.grid _
    _ ≤ _ := by
      apply le_trans _ (mul_le_mul cost lower (by positivity) (Real.exp_pos _).le)
      rw [mul_pow, mul_assoc, ← mul_assoc ((p.v : ℝ)^_), mul_comm _ (Real.exp (-1)),
        ← mul_assoc, ← Real.exp_add]
      simp

end Params
end OAI.NumberTheory.Langlands.Noise.Lattice
