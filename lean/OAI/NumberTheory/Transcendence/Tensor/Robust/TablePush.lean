module

public import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
public import OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec

/-!
# Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

/-- Stronger archimedean estimate using confusability. -/
def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)

section

variable [Fintype J] {T : Table I J X} {r : X → X → Prop}

theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _

theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i

end

section

variable [Fintype X]

/-- Push each tensor through a kernel. -/
def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d

variable {T : Table I J X}

theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _

variable [Fintype J]

theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}

theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)

end

/-! ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support.
-/

def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d

section

variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)

theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring

theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring

theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring

theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg

theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  -- Collect the ideal support in a single fiber, leave all
  -- other fibers as singletons.
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]

end

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
