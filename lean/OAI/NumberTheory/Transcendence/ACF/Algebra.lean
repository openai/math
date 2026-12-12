module

public import OAI.NumberTheory.Transcendence.ACF.Core
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Effective symbolic arithmetic in ACF

`acf_eff` rules:

* arithmetic including scalar operations on w.K, nat/int scalar
  multiplication, powers, casts (ratCast via numerator and denominator);
* sums/products over static finite sets, list products of `List.ofFn`
  or mapping from a static list;
* matrices and units (including GL);
* Pi basics.

Details:
* As in Core, use `[Logic]` as global hypothesis. `acf_eff` tries
  weakening of locals and application; `eff` alone is not expected
  to handle these.
* Units: use `.val` and ordinary operations; constructor `Units.mk`
  or `Units.mk0`. `ArithRules.asUnit` for a constructor with fallback.
* Matrices: constructor `Matrix.of`; determinant, inverse over field.
* Pi: static indexing type; lambda abstraction. For `Sum.elim`,
  `Option.elim`, `cond`, etc., the tag-typed input is static.
* Powers and smuls: need symbolic exponents (ℕ/ℤ); static suffices
  via Core bridge, **not** conversely for automation. E.g., to compute
  `x ^ μ.weight i`, useful if one has a rule producing symbolic
  descriptions of the weight.

Common hypothesis bundles for abstract semirings etc.:
`semiringSym`, `ringSym`, `fieldSym`, `mulSym`, `addSym` (need
`equality`, `branch`, `present` separately for some purposes).

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective

/-! ## Operations -/

def constSym (w : World) {X : Type} [SRep w X] (x : X) :=
  ALL Γ : Scene w, arity Γ ⟶ₑ sd Γ x

def mapper₂ (w : World) {X Y Z : Type} [SRep w X] [SRep w Y] [SRep w Z] (f : X → Y → Z) :=
  ALL (Γ : Scene w) (x : X) (y : Y), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (f x y)

def addSym (w : World) (R : Type) [SRep w R] [Zero R] [Add R] :=
  constSym w (0 : R) ∧ₑ mapper₂ w (fun x y : R => x + y)

def mulSym (w : World) (R : Type) [SRep w R] [One R] [Mul R] :=
  constSym w (1 : R) ∧ₑ mapper₂ w (fun x y : R => x * y)

def semiringSym (w : World) (R : Type) [SRep w R] [Semiring R] :=
  addSym w R ∧ₑ mulSym w R

def ringSym (w : World) (R : Type) [SRep w R] [Ring R] :=
  semiringSym w R ∧ₑ mapper w (fun x : R => -x)

def fieldSym (w : World) (R : Type) [SRep w R] [Field R] :=
  ringSym w R ∧ₑ mapper w (fun x : R => x⁻¹)

namespace ArithRules

@[effect] lemma map_sub :
    Can (ALL (w : World) (R : Type) [SRep w R] [SubNegMonoid R],
      addSym w R ⟶ₑ mapper w (fun x : R => -x) ⟶ₑ mapper₂ w (fun x y : R => x-y)) := by
  eff_intro' w R Γ x y
  beta_reduce
  rw [sub_eq_add_neg]
  acf_eff

@[effect] lemma map_div :
    Can (ALL (w : World) (R : Type) [SRep w R] [DivInvMonoid R],
      mulSym w R ⟶ₑ mapper w (fun x : R => x⁻¹) ⟶ₑ mapper₂ w (fun x y : R => x/y)) := by
  eff_intro' w R Γ x y
  beta_reduce
  rw [div_eq_mul_inv]
  acf_eff

@[effect] lemma map_pow :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mulSym w R ⟶ₑ mapper₂ w (fun (x : R) (n : ℕ) => x ^ n)) := by
  eff_intro' w R Γ x n +_ +_ +hn
  eff_apply can_nat_induction (fun k => sd Γ (x ^ k)) n
  · rw [pow_zero]; acf_eff
  · eff_intro' i
    rw [pow_succ]
    acf_eff
  · eff_apply hn

@[effect] lemma map_nsmul :
    Can (ALL (w : World) (R : Type) [SRep w R] [AddMonoid R],
      addSym w R ⟶ₑ mapper₂ w (fun (n : ℕ) (x : R) => n • x)) := by
  eff_intro' w R Γ n x +_ +hn
  eff_apply can_nat_induction (fun k => sd Γ (k • x)) n
  · rw [zero_nsmul]; acf_eff
  · eff_intro' i
    rw [succ_nsmul]
    acf_eff
  · eff_apply hn

@[effect] lemma map_natCast :
    Can (ALL (w : World) (R : Type) [SRep w R] [Semiring R],
      semiringSym w R ⟶ₑ mapper w (fun n : ℕ => (n : R))) := by
  eff_intro' w R Γ n
  beta_reduce
  rw [← nsmul_one]
  acf_eff

@[effect low] lemma sym_ofNat :
    Can (ALL (w : World) (R : Type) [SRep w R] [Semiring R],
      semiringSym w R ⟶ₑ INPUT n : ℕ, ALL [n.AtLeastTwo], constSym w (OfNat.ofNat n : R)) := by
  eff_intro' w R n Γ
  eff_change sd Γ (n : R)
  acf_eff

@[effect] lemma map_zpow :
    Can (ALL (w : World) (R : Type) [SRep w R] [DivInvMonoid R],
      mulSym w R ⟶ₑ mapper w (fun x : R => x⁻¹) ⟶ₑ mapper₂ w (fun (x : R) (m : ℤ) => x ^ m)) := by
  eff_intro' w R Γ x m +_ +_ +hm
  acf_rep at hm
  beta_reduce
  eff_destruct! m with [n] [n]
  · rw [zpow_natCast]
    acf_eff
  · rw [zpow_negSucc]
    acf_eff

@[effect] lemma map_zsmul :
    Can (ALL (w : World) (R : Type) [SRep w R] [SubNegMonoid R],
      addSym w R ⟶ₑ mapper w (fun x : R => -x) ⟶ₑ mapper₂ w (fun (m : ℤ) (x : R) => m • x)) := by
  eff_intro' w R Γ m x +_ +hm
  acf_rep at hm
  beta_reduce
  eff_destruct! m with [n] [n]
  · rw [natCast_zsmul]
    acf_eff
  · rw [negSucc_zsmul]
    acf_eff

@[effect] lemma map_intCast :
    Can (ALL (w : World) (R : Type) [SRep w R] [Ring R],
      ringSym w R ⟶ₑ mapper w (fun m : ℤ => (m : R))) := by
  eff_intro' w R Γ m
  beta_reduce
  rw [← zsmul_one]
  acf_eff

@[effect] lemma sym_ratCast :
    Can (ALL (w : World) (R : Type) [SRep w R] [Field R],
      fieldSym w R ⟶ₑ INPUT x : ℚ, constSym w (x : R)) := by
  eff_intro' w R x Γ
  rw [Rat.cast_def]
  acf_eff

@[effect] lemma map_smul_self :
    Can (ALL (w : World) (R : Type) [SRep w R] [Mul R],
      mapper₂ w (fun x y : R => x*y) ⟶ₑ mapper₂ w (fun x y : R => x • y)) := by
  eff_intro' w R Γ x y
  eff_change sd Γ (x*y)
  acf_eff

/-! ## Scalars -/

section
variable [Logic]

@[effect] lemma elem_neg :
    Can (ALL w : World, mapper w (fun x : w.K => -x)) := by
  eff_intro' w Γ x
  eff_apply Logic.identify
  · acf_eff
  eff_intro' δ y
  acf_via y + x = 0
  · acf_eff
  · exact propext (by simp [neg_eq_iff_add_eq_zero, add_comm])

@[effect] lemma elem_inv :
    Can (ALL w : World, mapper w (fun x : w.K => x⁻¹)) := by
  eff_intro' w Γ x
  eff_apply Logic.identify
  · acf_eff
  eff_intro' δ y
  acf_via (x = 0 ∧ y = 0) ∨ x*y = 1
  · acf_eff
  · by_cases h : x = 0
    · simp [h, eq_comm]
    · simp [h, mul_eq_one_iff_inv_eq₀ h]

@[effect low] lemma elem_field : Can (ALL w : World, fieldSym w w.K) := by acf_eff

@[effect] lemma equality_int : Can (ALL w : World, equality w ℤ) := by
  eff_intro' w Γ x y +_ +hx +hy
  acf_rep at hx
  acf_rep at hy
  acf_eff

end

@[effect] lemma nat_semiring : Can (ALL w : World, semiringSym w ℕ) := by
  eff_intro w
  eff_split <;> eff_split
  · acf_eff
  · eff_intro' Γ x y +_ +hx +hy
    acf_rep at hx
    acf_rep at hy
    acf_eff
  · acf_eff
  · eff_intro' Γ x y +_ +hx +hy
    acf_rep at hx
    acf_rep at hy
    acf_eff

@[effect] lemma int_ring : Can (ALL w : World, ringSym w ℤ) := by
  eff_intro w
  eff_split
  · eff_split <;> eff_split
    · acf_eff
    · eff_intro' Γ x y +_ +hx +hy
      acf_rep at hx
      acf_rep at hy
      acf_eff
    · acf_eff
    · eff_intro' Γ x y +_ +hx +hy
      acf_rep at hx
      acf_rep at hy
      acf_eff
  · eff_intro' Γ x +_ +hx
    acf_rep at hx
    acf_eff

/-! ## Folds -/

@[effect] lemma sd_iterate :
    Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w) (f : X → X),
      (ALL x, sd Γ x ⟶ₑ sd Γ (f x)) ⟶ₑ
      INPUT n, ALL x, sd Γ x ⟶ₑ sd Γ (f^[n] x)) := by
  eff_intro' w X Γ f
  eff_apply can_nat_induction (fun n => ALL x, sd Γ x ⟶ₑ sd Γ (f^[n] x))
  · simp only [Function.iterate_zero_apply]
    acf_eff
  · eff_intro' n x
    rw [Function.iterate_succ_apply']
    acf_eff

@[effect] lemma sd_prod_list :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R]
      (I : Type) [ERep I] (Γ : Scene w) (f : I → R),
      mulSym w R ⟶ₑ arity Γ ⟶ₑ (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT l, sd Γ (List.map f l).prod) := by
  eff_intro' w R I Γ f
  eff_apply can_list_induction I (fun l => sd Γ (List.map f l).prod)
  · rw [List.map_nil,List.prod_nil]
    acf_eff
  · eff_intro' i l
    rw [List.map_cons,List.prod_cons]
    acf_eff

@[effect] lemma sd_prod_ofFn :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R]
      (Γ : Scene w),
      mulSym w R ⟶ₑ arity Γ ⟶ₑ
      INPUT n : ℕ, ALL f : Fin n → R, (INPUT i, sd Γ (f i)) ⟶ₑ sd Γ (List.ofFn f).prod) := by
  eff_intro' w R Γ n f
  acf_via ((List.ofFn (id : Fin n → Fin n)).map f).prod
  · acf_eff
  · rw [List.map_ofFn,Function.comp_id]

@[effect] lemma sd_prod :
    Can (ALL (w : World) (R : Type) [SRep w R] [CommMonoid R]
      (I : Type) [ERep I] (Γ : Scene w) (f : I → R),
      mulSym w R ⟶ₑ arity Γ ⟶ₑ (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT s : Finset I, sd Γ (s.prod f)) := by
  eff_intro' w R I Γ f (s,qs)
  eff_obtain l hl := qs
  acf_via (l.map f).prod
  · acf_eff
  · unfold Finset.prod
    rw [← hl]
    rfl

@[effect] lemma sd_sum_list :
    Can (ALL (w : World) (R : Type) [SRep w R] [AddMonoid R]
      (I : Type) [ERep I] (Γ : Scene w) (f : I → R),
      addSym w R ⟶ₑ arity Γ ⟶ₑ (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT l, sd Γ (List.map f l).sum) := by
  eff_intro' w R I Γ f
  eff_apply can_list_induction I (fun l => sd Γ (List.map f l).sum)
  · rw [List.map_nil,List.sum_nil]
    acf_eff
  · eff_intro' i l
    rw [List.map_cons,List.sum_cons]
    acf_eff

@[effect] lemma sd_sum_ofFn :
    Can (ALL (w : World) (R : Type) [SRep w R] [AddMonoid R]
      (Γ : Scene w),
      addSym w R ⟶ₑ arity Γ ⟶ₑ
      INPUT n : ℕ, ALL f : Fin n → R, (INPUT i, sd Γ (f i)) ⟶ₑ sd Γ (List.ofFn f).sum) := by
  eff_intro' w R Γ n f
  acf_via ((List.ofFn (id : Fin n → Fin n)).map f).sum
  · acf_eff
  · rw [List.map_ofFn,Function.comp_id]

@[effect] lemma sd_sum :
    Can (ALL (w : World) (R : Type) [SRep w R] [AddCommMonoid R]
      (I : Type) [ERep I] (Γ : Scene w) (f : I → R),
      addSym w R ⟶ₑ arity Γ ⟶ₑ (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT s : Finset I, sd Γ (s.sum f)) := by
  eff_intro' w R I Γ f (s,qs)
  eff_obtain l hl := qs
  acf_via (l.map f).sum
  · acf_eff
  · unfold Finset.sum
    rw [← hl]
    rfl

/-! ## Pointwise -/

@[effect] lemma pi_add :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [Zero R] [Add R],
      addSym w R ⟶ₑ addSym w (I → R)) := by
  eff_intro' w I R
  eff_split
  · eff_intro' Γ
    eff_change sd Γ (fun _ : I => (0 : R))
    acf_eff
  · eff_intro' Γ x y
    eff_change sd Γ (fun i => x i + y i)
    acf_eff

@[effect] lemma pi_mul :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [One R] [Mul R],
      mulSym w R ⟶ₑ mulSym w (I → R)) := by
  eff_intro' w I R
  eff_split
  · eff_intro' Γ
    eff_change sd Γ (fun _ : I => (1 : R))
    acf_eff
  · eff_intro' Γ x y
    eff_change sd Γ (fun i => x i * y i)
    acf_eff

@[effect] lemma pi_neg :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [Neg R],
      mapper w (fun x : R => -x) ⟶ₑ mapper w (fun x : I → R => -x)) := by
  eff_intro' w I R Γ x
  eff_change sd Γ (fun i => -x i)
  acf_eff

@[effect] lemma pi_inv :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [Inv R],
      mapper w (fun x : R => x⁻¹) ⟶ₑ mapper w (fun x : I → R => x⁻¹)) := by
  eff_intro' w I R Γ x
  eff_change sd Γ (fun i => (x i)⁻¹)
  acf_eff

@[effect] lemma pi_smul :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] (S : Type) [SRep w S] [SMul S R],
      mapper₂ w (fun (s : S) (x : R) => s • x) ⟶ₑ mapper₂ w (fun (s : S) (x : I → R) => s • x)) := by
  eff_intro' w I R S Γ s x
  eff_change sd Γ (fun i => s • x i)
  acf_eff

@[effect] lemma sd_sum_elim :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R]
      (J : Type) [ERep J] (Γ : Scene w) (f : I → R) (g : J → R),
      (INPUT i, sd Γ (f i)) ⟶ₑ (INPUT j, sd Γ (g j)) ⟶ₑ sd Γ (Sum.elim f g)) := by
  eff_intro' w I R J Γ f g
  acf_rep
  eff_intro x
  eff_destruct! x with [i] [j] <;> [rw [Sum.elim_inl]; rw [Sum.elim_inr]] <;> acf_eff

@[effect] lemma sd_cond :
    Can (ALL (w : World) (R : Type) [SRep w R] (Γ : Scene w),
      INPUT b, ALL x y : R, sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (cond b x y)) := by
  eff_intro' w R Γ b x y
  rw [Bool.cond_eq_ite]
  acf_eff

@[effect] lemma sd_option_elim :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] (Γ : Scene w)
      (x : R) (f : I → R), sd Γ x ⟶ₑ (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT i, sd Γ (Option.elim i x f)) := by
  eff_intro' w I R Γ x f i
  eff_destruct! i with [] [i]
  · rw [Option.elim_none]
    acf_eff
  · rw [Option.elim_some]
    acf_eff

@[effect] lemma sd_dite :
    Can (ALL (w : World) (R : Type) [SRep w R] (Γ : Scene w),
      INPUT p : Prop, ALL [Decidable p] (f : p → R) (g : ¬p → R),
      (ALL h, sd Γ (f h)) ⟶ₑ (ALL h, sd Γ (g h)) ⟶ₑ sd Γ (dite p f g)) := by
  eff_intro' w R Γ p f g +hf +hg
  eff_cases h : p
  · eff
  · rw [dite_eq_left h]
    eff_apply hf h
  · rw [dite_eq_right h]
    eff_apply hg h

@[effect] lemma sd_comp :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] (J : Type) [ERep J]
      (Γ : Scene w) (f : I → R), (INPUT i, sd Γ (f i)) ⟶ₑ
      INPUT g : J → I, sd Γ (f ∘ g)) := by
  unfold Function.comp
  acf_eff

/-! ## Matrices -/

open Matrix

@[effect] lemma sd_matrix_of :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] (Γ : Scene w) (f : m → n → R),
      (INPUT i j, sd Γ (f i j)) ⟶ₑ sd Γ (Matrix.of f)) := by
  eff_intro' w m n R Γ f +h
  acf_rep
  eff_apply h

@[effect] lemma present_matrix :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      finData m ⟶ₑ finData n ⟶ₑ present w R ⟶ₑ present w (Matrix m n R)) := by
  eff_intro' w m n R
  eff_apply present_surj w (m → n → R) (Matrix m n R) Matrix.of Matrix.of.surjective
  · acf_eff
  · acf_eff

@[effect] lemma equality_matrix [Logic] :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      listAll m ⟶ₑ listAll n ⟶ₑ equality w R ⟶ₑ equality w (Matrix m n R)) := by
  eff_intro' w m n R Γ x y
  rw [← Matrix.ext_iff]
  acf_eff

@[effect] lemma branch_matrix :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      branch w R ⟶ₑ branch w (Matrix m n R)) := by
  eff_intro' w m n R Γ p x y
  acf_via Matrix.of fun i j => if p then x i j else y i j
  · acf_eff
  · ext; rw [of_apply]; split <;> rfl

@[effect] lemma matrix_add :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [Zero R] [Add R],
      addSym w R ⟶ₑ addSym w (Matrix m n R)) := by
  eff_intro' w m n R
  eff_split
  · eff_intro' Γ
    eff_change sd Γ (Matrix.of fun _ : m => fun _ : n => (0 : R))
    acf_eff
  · eff_intro' Γ x y
    eff_change sd Γ (Matrix.of fun i j => x i j + y i j)
    acf_eff

@[effect] lemma matrix_neg :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [Neg R],
      mapper w (fun x : R => -x) ⟶ₑ mapper w (fun x : Matrix m n R => -x)) := by
  eff_intro' w m n R Γ x
  eff_change sd Γ (Matrix.of fun i j => -x i j)
  acf_eff

@[effect] lemma matrix_smul :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R]
      (S : Type) [SRep w S] [SMul S R],
      mapper₂ w (fun (s : S) (x : R) => s • x) ⟶ₑ mapper₂ w (fun (s : S) (x : Matrix m n R) => s • x)) := by
  eff_intro' w m n R S Γ s x
  eff_change sd Γ (Matrix.of fun i j => s • x i j)
  acf_eff

@[effect] lemma matrix_transpose :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      mapper w (fun x : Matrix m n R => xᵀ)) := by
  eff_intro' w m n R Γ x
  eff_change sd Γ (Matrix.of fun i j => x j i)
  acf_eff

@[effect] lemma matrix_diagonal :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [DecidableEq n] [Zero R],
      decEqE n ⟶ₑ constSym w (0 : R) ⟶ₑ mapper w (fun f : n → R => diagonal f)) := by
  eff_expand diagonal
  acf_eff

@[effect] lemma matrix_one :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [DecidableEq n] [Zero R] [One R],
      decEqE n ⟶ₑ constSym w (0 : R) ⟶ₑ constSym w (1 : R) ⟶ₑ constSym w (1 : Matrix n n R)) := by
  eff_intro' w n R Γ
  eff_change sd Γ (diagonal (fun _ : n => (1 : R)))
  acf_eff

@[effect] lemma matrix_submatrix :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R]
      (m' n' : Type) [ERep m'] [ERep n'],
      INPUT (f : m' → m) (g : n' → n), mapper w (fun x : Matrix m n R => x.submatrix f g)) := by
  unfold submatrix
  acf_eff

@[effect] lemma matrix_col :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      mapper w (fun x : Matrix m n R => x.col)) := by
  eff_intro' w m n R Γ x
  eff_change sd Γ (fun i j => x j i)
  acf_eff

@[effect] lemma matrix_diag :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R],
      mapper w (fun x : Matrix n n R => x.diag)) := by
  unfold Matrix.diag
  acf_eff

@[effect] lemma matrix_row :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R],
      mapper w (fun x : Matrix m n R => x.row)) := by
  eff_intro' w m n R Γ x
  eff_change sd Γ (fun i j => x i j)
  acf_eff

@[effect] lemma sd_matrix_map :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] (S : Type) [SRep w S]
      (Γ : Scene w) (x : Matrix m n R) (f : R → S),
      sd Γ x ⟶ₑ (ALL r, sd Γ r ⟶ₑ sd Γ (f r)) ⟶ₑ sd Γ (x.map f)) := by
  unfold Matrix.map
  acf_eff

@[effect low] lemma sd_matrix_map_static :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [ERep R] (S : Type) [SRep w S]
      (Γ : Scene w) (f : R → S),
      (INPUT r, sd Γ (f r)) ⟶ₑ INPUT x : Matrix m n R, sd Γ (x.map f)) := by
  unfold Matrix.map
  acf_eff

@[effect] lemma matrix_mul :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [Semiring R]
      (l : Type) [ERep l] [Fintype l],
      finData l ⟶ₑ semiringSym w R ⟶ₑ
      mapper₂ w (fun (x : Matrix m l R) (y : Matrix l n R) => x*y)) := by
  eff_intro' w m n R l Γ x y
  acf_rep
  eff_intro i j
  beta_reduce
  rw [Matrix.mul_apply]
  acf_eff

@[effect] lemma dotProd :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [Semiring R] [Fintype I],
      finData I ⟶ₑ semiringSym w R ⟶ₑ mapper₂ w (fun x y : I → R => x ⬝ᵥ y)) := by
  unfold dotProduct
  acf_eff

@[effect] lemma matrix_mulVec :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [Semiring R] [Fintype n],
      finData n ⟶ₑ semiringSym w R ⟶ₑ
      mapper₂ w (fun (x : Matrix m n R) (y : n → R) => x *ᵥ y)) := by
  unfold Matrix.mulVec
  acf_eff

@[effect] lemma matrix_vecMul :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [Semiring R] [Fintype m],
      finData m ⟶ₑ semiringSym w R ⟶ₑ
      mapper₂ w (fun (x : m → R) (y : Matrix m n R) => x ᵥ* y)) := by
  unfold Matrix.vecMul
  acf_eff

@[effect] lemma matrix_trace :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [AddCommMonoid R] [Fintype n],
      finData n ⟶ₑ addSym w R ⟶ₑ mapper w (fun x : Matrix n n R => x.trace)) := by
  unfold Matrix.trace
  acf_eff

/-- Recursive expansion, as in Eff.Matrix. -/
lemma det_fin :
    Can (ALL (w : World) (R : Type) [SRep w R] [CommRing R],
      ringSym w R ⟶ₑ INPUT n : ℕ,
      mapper w (fun x : Matrix (Fin n) (Fin n) R => x.det)) := by
  eff_intro' w R
  eff_apply can_nat_induction
  · eff_intro' Γ A
    beta_reduce
    rw [Matrix.det_fin_zero]
    acf_eff
  · eff_intro' n Γ A
    beta_reduce
    rw [Matrix.det_succ_row_zero]
    acf_eff

@[effect] lemma matrix_det :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [CommRing R]
      [Fintype n] [DecidableEq n],
      finData n ⟶ₑ ringSym w R ⟶ₑ mapper w (fun x : Matrix n n R => x.det)) := by
  eff_intro' w n R Γ A
  eff_obtain d e := can_equiv_fin n
  · eff
  beta_reduce
  rw [← det_submatrix_equiv_self e]
  eff_apply det_fin w R d <;> acf_eff

@[effect] lemma pi_update :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [DecidableEq I],
      decEqE I ⟶ₑ INPUT i : I, mapper₂ w (fun (f : I → R) (x : R) => Function.update f i x)) := by
  eff_intro' w I R i Γ f x
  acf_rep
  eff_intro j
  beta_reduce
  rw [Function.update_apply]
  acf_eff

@[effect] lemma pi_single :
    Can (ALL (w : World) (I R : Type) [ERep I] [SRep w R] [DecidableEq I] [Zero R],
      decEqE I ⟶ₑ constSym w (0 : R) ⟶ₑ
      INPUT i : I, mapper w (fun x : R => (Pi.single i x : I → R))) := by
  eff_intro' w I R i Γ x
  acf_rep
  eff_intro j
  beta_reduce
  rw [Pi.single_apply]
  acf_eff

@[effect] lemma matrix_updateRow :
    Can (ALL (w : World) (m n R : Type) [ERep m] [ERep n] [SRep w R] [DecidableEq m],
      decEqE m ⟶ₑ INPUT i : m,
      mapper₂ w (fun (A : Matrix m n R) b => A.updateRow i b)) := by
  eff_intro' w m n R i Γ A b
  acf_rep
  eff_intro j k
  beta_reduce
  rw [Matrix.updateRow_apply]
  acf_eff

@[effect] lemma matrix_adjugate :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [CommRing R]
      [Fintype n] [DecidableEq n],
      finData n ⟶ₑ ringSym w R ⟶ₑ mapper w (fun x : Matrix n n R => x.adjugate)) := by
  eff_intro' w n R Γ A
  acf_rep
  eff_intro i j
  beta_reduce
  rw [Matrix.adjugate_apply]
  acf_eff

@[effect] lemma matrix_inv :
    Can (ALL (w : World) (n R : Type) [ERep n] [SRep w R] [Field R]
      [Fintype n] [DecidableEq n],
      finData n ⟶ₑ fieldSym w R ⟶ₑ mapper w (fun x : Matrix n n R => x⁻¹)) := by
  eff_intro' w n R Γ A
  beta_reduce
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  acf_eff

/-! ## Units -/

@[effect] lemma units_val :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R] (Γ : Scene w) (x : Rˣ),
      sd Γ x ⟶ₑ sd Γ x.val) := by
  eff_intro' w R Γ x +h
  acf_rep at h
  acf_eff

@[effect] lemma units_inv :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R] (Γ : Scene w) (x : Rˣ),
      sd Γ x ⟶ₑ sd Γ x.inv) := by
  eff_intro' w R Γ x +h
  acf_rep at h
  eff_apply h eff_snd

@[effect] lemma units_mk :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R] (Γ : Scene w) (x y : R),
      sd Γ x ⟶ₑ sd Γ y ⟶ₑ ALL h h', sd Γ (Units.mk x y h h')) := by
  eff_intro' w R Γ x y h h'
  eff_change sd Γ x ∧ₑ sd Γ y
  acf_eff

@[effect] lemma units_mk0 :
    Can (ALL (w : World) (R : Type) [SRep w R] [GroupWithZero R],
      mapper w (fun x : R => x⁻¹) ⟶ₑ ALL (Γ : Scene w) (x : R) (h : x ≠ 0),
      arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (Units.mk0 x h)) := by
  unfold Units.mk0
  acf_eff

@[effect] lemma units_inv_op :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mapper w (fun x : Rˣ => x⁻¹)) := by
  eff_intro' w R Γ x
  eff_change sd Γ x.inv ∧ₑ sd Γ x.val
  acf_eff

@[effect] lemma units_mul :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R], mulSym w R ⟶ₑ mulSym w Rˣ) := by
  eff_intro' w R
  eff_split
  · eff_intro' Γ
    eff_change sd Γ (1 : R) ∧ₑ sd Γ (1 : R)
    acf_eff
  · eff_intro' Γ x y
    eff_change sd Γ (x.val*y.val) ∧ₑ sd Γ (y.inv*x.inv)
    acf_eff

@[effect] lemma units_branch :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R], branch w R ⟶ₑ branch w Rˣ) := by
  eff_intro' w R Γ p x y
  acf_rep
  rw [apply_ite Units.val, apply_ite Inv.inv, apply_ite Units.val]
  acf_eff

@[effect] lemma units_equality :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R], equality w R ⟶ₑ equality w Rˣ) := by
  eff_intro' w R Γ x y
  rw [Units.ext_iff]
  acf_eff

/-- Make a unit from a valid pair; otherwise return 1. -/
def asUnit {R : Type} [Monoid R] (x y : R) : Rˣ :=
  open Classical in
  if h : x*y = 1 ∧ y*x = 1 then ⟨x,y,h.1,h.2⟩ else 1

lemma asUnit_eq {R : Type} [Monoid R] (u : Rˣ) : asUnit u.val u.inv = u :=
  dite_eq_left ⟨u.val_inv,u.inv_val⟩

@[effect] lemma mapper_asUnit [Logic] :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mulSym w R ⟶ₑ branch w R ⟶ₑ equality w R ⟶ₑ mapper₂ w (@asUnit R _)) := by
  classical
  eff_intro' w R Γ x y
  acf_rep
  eff_split
  · acf_via if x*y = 1 ∧ y*x = 1 then x else 1
    · acf_eff
    · unfold asUnit
      split_ifs <;> rfl
  · acf_via if x*y = 1 ∧ y*x = 1 then y else 1
    · acf_eff
    · unfold asUnit
      split_ifs <;> rfl

@[effect] lemma units_present [Logic] :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mulSym w R ⟶ₑ branch w R ⟶ₑ equality w R ⟶ₑ present w R ⟶ₑ present w Rˣ) := by
  eff_intro' w R
  eff_apply present_surj w (R × R) Rˣ (fun p => asUnit p.1 p.2)
    (fun u => ⟨(u.val,u.inv), asUnit_eq u⟩)
  · acf_eff
  · acf_eff

@[effect] lemma sd_isUnit [Logic] :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mulSym w R ⟶ₑ equality w R ⟶ₑ present w R ⟶ₑ mapper w (@IsUnit R _)) := by
  eff_intro' w R Γ x
  rw [isUnit_iff_exists]
  acf_eff

/-! ## Validation examples -/

section
variable [Logic]

/-- An example of describing an ACF condition with parameters. -/
example :
    Can (ALL (w : World) (n : Type) [ERep n] [DecidableEq n] [Fintype n]
      (Γ : Scene w),
      finData n ⟶ₑ arity Γ ⟶ₑ INPUT d : ℤ, ALL (x : Matrix n n w.K) (z : w.K),
      sd Γ x ⟶ₑ sd Γ z ⟶ₑ
      sd Γ (∃ A : GL n w.K, A.val.det = z ∧ (A^d).val * x = x * (A^d).val)) := by
  acf_eff

end
end ArithRules
end OAI.NumberTheory.Transcendence.ACF
