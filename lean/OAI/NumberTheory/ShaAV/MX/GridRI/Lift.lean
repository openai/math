module

public import OAI.NumberTheory.ShaAV.MX.RI.HasRI
public import OAI.NumberTheory.ShaAV.MX.RI.Short
public import OAI.NumberTheory.ShaAV.Taylor.Core
public import OAI.NumberTheory.ShaAV.Taylor.Index


noncomputable section
namespace SAV.MX.GridRI

open MvPowerSeries

variable {σ I U V : Type} [Fintype U] [Fintype V]
variable {w : σ → ℕ} {N : ℕ}
variable (A : I → U → MvPowerSeries σ ℂ) (B : V → MvPowerSeries σ ℂ)

local notation "J" => Taylor.idx w N
local notation "cut" => Taylor.cut w N

section defs
variable (w N)

@[expose] public def down : Matrix J V ℂ :=
  Matrix.of fun d b => coeff d.val (B b)

@[expose] public def up : Matrix (I × J) (U × V) ℂ :=
  Matrix.of fun row col => coeff row.2.val (A row.1 col.1 * B col.2)

end defs

variable [Fintype (Taylor.idx w N)] [DecidableEq σ]

private theorem solve (D : Matrix V J ℂ) (h : down w N B * D = 1)
    (p : MvPowerSeries σ ℂ) :
    cut (∑ b, B b * C (∑ d, D b d * coeff d.val p)) = cut p := by
  refine (Taylor.cut_eq_cut_iff ..).2 fun d hd => ?_
  simp only [map_sum, coeff_mul_C, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  let r : J := ⟨d, hd⟩
  calc
    _ = ∑ t, (down w N B * D) r t * coeff t.val p := by
      simp only [Matrix.mul_apply, down, Matrix.of_apply, r, Finset.sum_mul]
    _ = _ := by simp [h, Matrix.one_apply, r]

variable [DecidableEq I] (c : U → U → ℂ)

/-- The separator condition, grouped by the left word. -/
@[expose] public def Separates : Prop :=
  ∀ i j, (∑ a, A i a * ∑ t, C (c a t) * A j t) = if i = j then 1 else 0

private def target (j : I) (s : J) (a : U) : MvPowerSeries σ ℂ :=
  (∑ t, C (c a t) * A j t) * monomial s.val 1

private def solution (D : Matrix V J ℂ) (j : I) (s : J) (a : U) (b : V) : ℂ :=
  ∑ d, D b d * coeff d.val (target A c j s a)

private theorem lift (hsep : Separates A c)
    (D : Matrix V J ℂ) (hD : down w N B * D = 1)
    (P : ℂ → Prop) (hP : ∀ j s a b, P (solution A c D j s a b)) :
    HasRI P (up w N A B) := by
  refine HasRI.of_columns fun ⟨j, s⟩ =>
    ⟨fun k => solution A c D j s k.1 k.2, fun _ => hP .., ?_⟩
  rintro ⟨i, r⟩
  have hc :
      cut (∑ a, A i a * ∑ b, B b * C (solution A c D j s a b)) =
        cut (if i = j then monomial s.val 1 else 0) := by
    calc
      _ = cut (∑ a, A i a * target A c j s a) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold solution
        rw [map_mul, map_mul, solve B D hD]
      _ = _ := by
        simp only [target, ← mul_assoc, ← Finset.sum_mul, hsep i j]
        split <;> simp
  have he := (Taylor.cut_eq_cut_iff ..).1 hc r.val r.property
  simp only [Finset.mul_sum, ← mul_assoc, map_sum, coeff_mul_C] at he
  rw [Fintype.sum_prod_type]
  refine he.trans ?_
  by_cases h : i = j
  · simp [h, coeff_monomial]
  · simp [h]

omit [Fintype (Taylor.idx w N)] [DecidableEq σ] [DecidableEq I] in
private theorem coeff_target (j : I) (s d : J) (a : U) :
    coeff d.val (target A c j s a) = 0 ∨
    ∃ t : J, coeff d.val (target A c j s a) =
      ∑ u, c a u * coeff t.val (A j u) := by
  unfold target
  rw [coeff_mul_monomial]
  split
  case isFalse => exact Or.inl rfl
  case isTrue h =>
    have hd : (d.val - s.val).weight w ≤ N := by
      apply le_trans _ d.property
      have := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le h)
      rw [map_add] at this
      exact Nat.le.intro this
    right
    exact ⟨⟨_, hd⟩, by simp only [mul_one, map_sum, coeff_C_mul]⟩

public theorem lift_integral (hsep : Separates A c) (R : Subring ℂ)
    (hc : ∀ a t, c a t ∈ R)
    (hA : ∀ i a (d : J), coeff d.val (A i a) ∈ R)
    (hB : HasRI (· ∈ R) (down w N B)) :
    HasRI (· ∈ R) (up w N A B) := by
  obtain ⟨D, hD, h⟩ := hB
  refine lift A B c hsep D hD _ fun j s a b => ?_
  refine R.sum_mem fun d _ => R.mul_mem (h b d) ?_
  rcases coeff_target A c j s d a with e | ⟨t, e⟩
  · exact e ▸ R.zero_mem
  · rw [e]
    exact R.sum_mem fun u _ => R.mul_mem (hc ..) (hA j u t)

public theorem lift_short (hsep : Separates A c)
    {K : OAI.NumberTheory.ShaFiniteness.Amb} {S : Set Nat.Primes}
    {ca cb cc cu cj : ℝ}
    (hu : (Fintype.card U : ℝ) ≤ Real.exp cu)
    (hj : (Fintype.card J : ℝ) ≤ Real.exp cj)
    (hc : ∀ a t, Short K S cc (c a t))
    (hA : ∀ i a (d : J), Short K S ca (coeff d.val (A i a)))
    (hB : HasRI (Short K S cb) (down w N B)) :
    HasRI (Short K S (cb + (cc + ca + cu) + cj)) (up w N A B) := by
  obtain ⟨D, hD, h⟩ := hB
  refine lift A B c hsep D hD _ fun j s a b => ?_
  refine Short.sum_univ hj fun d => (h b d).mul ?_
  rcases coeff_target A c j s d a with e | ⟨t, e⟩
  · exact e ▸ Short.zero
  · rw [e]
    exact Short.sum_univ hu fun u => (hc ..).mul (hA j u t)

end SAV.MX.GridRI
