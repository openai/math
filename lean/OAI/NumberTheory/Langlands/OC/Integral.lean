module

public import OAI.NumberTheory.Langlands.OC.Input

/-!
# Integral matrix estimates

For constructing ordinary coordinates per Paper 1
Theorem `exist:prescribed`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open _root_.NumberField

namespace Mat

variable {s : Scale} {F : LField} {X Y Z W : Space s}
variable {M N : Mat X Y F} {b c : ℝ}

lemma Integral.grade (h : M.Integral) : X.grade = Y.grade := h.choose_spec.grade

lemma Under.integral (h : M.Under b) : M.Integral := ⟨_,h⟩

lemma Under.mono (h : M.Under b) (le : b ≤ c) : M.Under c :=
  ⟨h.grade,h.nonneg.trans le,h.finite,fun i v y x ↦
    (h.infinite i v y x).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)))⟩

lemma under_of_01 (g : X.grade = Y.grade)
    (h : ∀ i y x, M i y x = 0 ∨ M i y x = 1) : M.Under 0 := by
  refine ⟨g,le_rfl,?_,?_⟩ <;>
    intro i v y x <;>
    rcases h i y x with e|e <;> simp [e]

lemma Under.transpose (h : M.Under b) : M.transpose.Under b :=
  ⟨h.grade.symm,h.nonneg,fun i v x y ↦ h.finite i v y x,
    fun i v x y ↦ h.infinite i v y x⟩

lemma Under.neg (h : M.Under b) : (-M).Under b :=
  ⟨h.grade,h.nonneg,fun i v y x ↦ by simpa using h.finite i v y x,
    fun i v y x ↦ by
      change v.val (-M i y x) ≤ _
      simp
      exact h.infinite i v y x⟩

lemma Under.add (h : M.Under b) (h' : N.Under c) :
    (M + N).Under (1 + max b c) := by
  refine ⟨h.grade,add_nonneg zero_le_one (h.nonneg.trans (le_max_left ..)),?_,?_⟩
  · exact fun i v y x ↦ (v.isNonarchimedean _ _).trans
      (max_le (h.finite i v y x) (h'.finite i v y x))
  · intro i v y x
    rw [add_mul,one_mul,Real.exp_add]
    have z := (v.val.add_le _ _).trans (add_le_add
      ((h.mono (le_max_left b c)).infinite i v y x)
      ((h'.mono (le_max_right b c)).infinite i v y x))
    rw [← two_mul] at z
    refine z.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 1 ≤ (s.K i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (s.K_pos i)
    exact (by linarith : (2:ℝ) ≤ _ + 1).trans (Real.add_one_le_exp (s.K i))

private lemma prod_fin {v : FinPlace F} {x y : F} (h : v.toPlace.abv x ≤ 1)
    (h' : v.toPlace.abv y ≤ 1) : v.toPlace.abv (x * y) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.toPlace.abv.nonneg _) h).trans h'

private lemma prod_inf {v : InfinitePlace F} {x y : F} {k : ℝ} (h : v x ≤ Real.exp (b*k))
    (h' : v y ≤ Real.exp (c*k)) : v (x * y) ≤ Real.exp ((b+c)*k) := by
  rw [map_mul,add_mul,Real.exp_add]
  exact mul_le_mul h h' (v.val.nonneg _) (Real.exp_pos _).le

lemma Under.tensor {N : Mat Z W F} (h : M.Under b) (h' : N.Under c) :
    (M.tensor N).Under (b+c) :=
  ⟨congrArg₂ (·+·) h.grade h'.grade,add_nonneg h.nonneg h'.nonneg,
    fun i v _ _ ↦ prod_fin (h.finite i v _ _) (h'.finite i v _ _),
    fun i v _ _ ↦ prod_inf (h.infinite i v _ _) (h'.infinite i v _ _)⟩

lemma Under.smul {a : s.ι → F} (h : (scalar a).Under b) (h' : M.Under c) :
    (a • M).Under (b+c) :=
  ⟨h'.grade,add_nonneg h.nonneg h'.nonneg,
    fun i v y x ↦ prod_fin (h.finite i v () ()) (h'.finite i v y x),
    fun i v y x ↦ prod_inf (h.infinite i v () ()) (h'.infinite i v y x)⟩

lemma Under.seq {N : Mat Y Z F} (h : M.Under b) (h' : N.Under c) {d : ℝ}
    (hd : 0 ≤ d) (hw : ∀ i, (Fintype.card (Y.basis i) : ℝ) ≤ Real.exp (d * s.K i)) :
    (M.seq N).Under (d+(b+c)) := by
  refine ⟨h.grade.trans h'.grade,add_nonneg hd (add_nonneg h.nonneg h'.nonneg),?_,?_⟩
  · intro i v z x
    rw [seq_apply,Matrix.mul_apply]
    rcases (Finset.univ (α := Y.basis i)).eq_empty_or_nonempty with q|q
    · simp [q]
    · exact (v.isNonarchimedean.apply_sum_le_sup q).trans (Finset.sup'_le _ _ fun y _ ↦
        prod_fin (h'.finite i v z y) (h.finite i v y x))
  · intro i v z x
    rw [seq_apply,Matrix.mul_apply,add_mul,Real.exp_add,add_comm b c]
    have q := (v.val.sum_le Finset.univ (fun y ↦ N i z y * M i y x)).trans
      (Finset.sum_le_sum fun y _ ↦ prod_inf (h'.infinite i v z y) (h.infinite i v y x))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_right (hw i) (Real.exp_pos _).le)

lemma Integral.transpose (h : M.Integral) : M.transpose.Integral :=
  h.choose_spec.transpose.integral

lemma Integral.neg (h : M.Integral) : (-M).Integral :=
  h.choose_spec.neg.integral

lemma Integral.add (h : M.Integral) (h' : N.Integral) : (M+N).Integral :=
  (h.choose_spec.add h'.choose_spec).integral

lemma Integral.sub (h : M.Integral) (h' : N.Integral) : (M-N).Integral := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma Integral.tensor {N : Mat Z W F} (h : M.Integral) (h' : N.Integral) :
    (M.tensor N).Integral :=
  (h.choose_spec.tensor h'.choose_spec).integral

lemma Integral.smul {a : s.ι → F} (h : (scalar a).Integral) (h' : M.Integral) :
    (a • M).Integral :=
  (h.choose_spec.smul h'.choose_spec).integral

lemma Integral.scalar_mul {a b : s.ι → F} (h : (scalar a).Integral)
    (h' : (scalar b).Integral) : (scalar (a*b)).Integral :=
  h.smul h'

variable (F)

lemma under_zero (g : X.grade = Y.grade) : (0 : Mat X Y F).Under 0 :=
  under_of_01 g (fun _ _ _ ↦ .inl rfl)

lemma under_ofFn (g : X.grade = Y.grade) (f) : (ofFn f : Mat X Y F).Under 0 := by
  apply under_of_01 g
  intro i y x
  rw [ofFn_apply]
  split
  · exact .inr rfl
  · exact .inl rfl

lemma under_scalar_one : (scalar (1 : s.ι → F)).Under 0 :=
  under_of_01 rfl (fun _ _ _ ↦ .inr rfl)

lemma under_id (X : Space s) : (id (R := F) X).Under 0 :=
  under_ofFn F rfl _

lemma under_braid (X Y : Space s) : (braid (R := F) X Y).Under 0 :=
  under_ofFn F (add_comm ..) _

lemma under_assoc (X Y Z : Space s) : (assoc (R := F) X Y Z).Under 0 :=
  under_ofFn F (add_assoc ..) _

lemma under_lUnit (X : Space s) : (lUnit (R := F) X).Under 0 :=
  under_ofFn F (zero_add _) _

lemma under_rUnit (X : Space s) : (rUnit (R := F) X).Under 0 :=
  under_ofFn F (X := X.tensor _) (Y := X) (add_zero _) _

lemma under_inl (g : X.grade = Y.grade) : (inl (R := F) X Y).Under 0 :=
  under_ofFn F (max_eq_left g.ge).symm _

lemma under_inr (g : X.grade = Y.grade) : (inr (R := F) X Y).Under 0 :=
  under_ofFn F (max_eq_right g.le).symm _

lemma under_fst (g : X.grade = Y.grade) : (fst (R := F) X Y).Under 0 :=
  (under_inl F g).transpose

lemma under_snd (g : X.grade = Y.grade) : (snd (R := F) X Y).Under 0 :=
  (under_inr F g).transpose

end Mat

namespace Syntax

variable (A : Syntax) (s : Scale)

abbrev multiplicity : ℕ :=
  ind 1 1 (fun _ _ _ a b ↦ a+b) (fun _ _ a b ↦ a*b) A

lemma multiplicity_pos : 0 < A.multiplicity := by
  induction A using ind with
  | unit | reg => exact Nat.one_pos
  | bip _ _ _ h k => exact Nat.add_pos_left h _
  | tensor _ _ h k => exact Nat.mul_pos h k

lemma card_basis (i) :
    Fintype.card ((A.space s).basis i) = A.multiplicity * s.K i ^ A.grade := by
  induction A using ind with
  | unit =>
    change Fintype.card Unit = 1 * _ ^ 0
    simp
  | reg =>
    change Fintype.card (Fin _) = 1 * _ ^ 1
    simp
  | bip A B he h k =>
    change Fintype.card ((A.space s).basis i ⊕ (B.space s).basis i) =
      (A.multiplicity + B.multiplicity) * s.K i ^ max A.grade B.grade
    rw [Fintype.card_sum,h,k,max_eq_left he.ge,add_mul,he]
  | tensor A B h k =>
    change Fintype.card ((A.space s).basis i × (B.space s).basis i) =
      (A.multiplicity * B.multiplicity) * s.K i ^ (A.grade + B.grade)
    rw [Fintype.card_prod,h,k,pow_add,mul_mul_mul_comm]

lemma card_le_exp (i) :
    (Fintype.card ((A.space s).basis i) : ℝ) ≤
      Real.exp ((A.multiplicity + A.grade : ℝ) * s.K i) := by
  have hk : 1 ≤ (s.K i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (s.K_pos i)
  have bnd (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [card_basis,Nat.cast_mul,Nat.cast_pow,add_mul,Real.exp_add,Real.exp_nat_mul _ A.grade]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
      hk).trans (bnd _)
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (bnd _) _

end Syntax

lemma Mat.Integral.seq {s : Scale} {F : LField} {X Z : Space s} {A : Syntax}
    {M : Mat X (A.space s) F} {N : Mat (A.space s) Z F} (h : M.Integral) (h' : N.Integral) :
    (M.seq N).Integral :=
  (h.choose_spec.seq h'.choose_spec (by positivity) (A.card_le_exp s)).integral

end OAI.NumberTheory.Langlands.OC
