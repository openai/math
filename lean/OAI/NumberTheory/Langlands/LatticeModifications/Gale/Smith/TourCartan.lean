module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import OAI.NumberTheory.Langlands.LatticeModifications.MerPole

/-!
# Two-sided diagonalization for the tag-field pickup

General linear algebra over any ultrametric normed field. Pivot clearing
by shears, maximizing number of isolated diagonal slots.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

namespace Smith
open Real Matrix

variable {K : Type} {ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Two-sided log norm bound for a frame. -/
def Fee (a : GL ι K) (b : ℝ) : Prop :=
  (∀ i j, ‖a.val i j‖ ≤ exp b) ∧ ∀ i j, ‖(a⁻¹).val i j‖ ≤ exp b

variable {a a' : GL ι K} {b b' : ℝ}

lemma Fee.inv (h : Fee a b) : Fee a⁻¹ b :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma Fee.one : Fee (1 : GL ι K) 0 := by
  constructor <;> intro i j <;> by_cases h : i = j <;> simp [h]

lemma Fee.le (h : Fee a 0) (i j : ι) : ‖a.val i j‖ ≤ 1 := by simpa using h.1 i j

lemma Fee.mono (h : Fee a b) (hb : b ≤ b') : Fee a b' :=
  ⟨fun i j => (h.1 i j).trans (exp_le_exp.mpr hb), fun i j => (h.2 i j).trans (exp_le_exp.mpr hb)⟩

lemma Fee.mul [IsUltrametricDist K] (h : Fee a b) (h' : Fee a' b') :
    Fee (a * a') (b + b') := by
  constructor
  · intro i j
    rw [Units.val_mul, mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun k _ => ?_
    rw [norm_mul, exp_add]
    exact mul_le_mul (h.1 i k) (h'.1 k j) (norm_nonneg _) (exp_pos _).le
  · intro i j
    rw [_root_.mul_inv_rev, Units.val_mul, mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun k _ => ?_
    rw [norm_mul, add_comm b _, exp_add]
    exact mul_le_mul (h'.2 i k) (h.2 k j) (norm_nonneg _) (exp_pos _).le

lemma Fee.prod [IsUltrametricDist K] (h : Fee a 0) (h' : Fee a' 0) :
    Fee (a * a') 0 := (h.mul h').mono (add_zero _).le

section Pivot

private def col (k : ι) (x : ι → K) : Matrix ι ι K :=
  .of fun i j => if k = j then x i else 0

private lemma col_mul (k : ι) (x : ι → K) (m : Matrix ι ι K) (i j : ι) :
    (col k x * m) i j = x i * m k j := by
  simp [col, mul_apply, ite_mul]

private lemma shear (k : ι) (x : ι → K) (hx : x k = 0) (hb : ∀ i, ‖x i‖ ≤ 1) :
    ∃ u : GL ι K, Fee u 0 ∧ u.val = 1 - col k x := by
  have sq : col k x * col k x = 0 := by
    ext i j
    rw [col_mul]
    simp [col, hx]
  refine ⟨⟨_, 1 + col k x, ?_, ?_⟩, ?_, rfl⟩
  · simp [sub_mul, mul_add, sq]
  · simp [mul_sub, add_mul, sq]
  · constructor
    · change ∀ i j, ‖(1 - col k x) i j‖ ≤ _
      intro i j
      by_cases h : i = j
      · subst j; by_cases hk : k = i <;> simp_all [col]
      · by_cases hk : k = j <;> simp [col, h, hk, hb]
    · change ∀ i j, ‖(1 + col k x) i j‖ ≤ _
      intro i j
      by_cases h : i = j
      · subst j; by_cases hk : k = i <;> simp_all [col]
      · by_cases hk : k = j <;> simp [col, h, hk, hb]

private def iso (m : GL ι K) (i : ι) :=
  ∀ j, i ≠ j → m.val i j = 0 ∧ m.val j i = 0

private def tr (u : GL ι K) : GL ι K where
  val := u.valᵀ
  inv := (u⁻¹).valᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
  inv_val := by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]

private lemma col_tr (m : Matrix ι ι K) (k : ι) (y : ι → K) (i j : ι) :
    (m * (col k y)ᵀ) i j = m i k * y j := by
  simp [col, mul_apply, mul_ite]

private lemma clean (m : GL ι K) (k : ι)
    (hv : m.val k k ≠ 0)
    (hc : ∀ i, ‖m.val i k‖ ≤ ‖m.val k k‖)
    (hr : ∀ j, ‖m.val k j‖ ≤ ‖m.val k k‖) :
    ∃ u v, Fee u 0 ∧ Fee v 0 ∧ ∀ i, i = k ∨ iso m i → iso (u * m * v) i := by
  let x := fun i => if i = k then 0 else m.val i k / m.val k k
  let y := fun j => if j = k then 0 else m.val k j / m.val k k
  have hx : ∀ i, ‖x i‖ ≤ 1 := fun i => by
    dsimp [x]; split
    · simp
    · rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hv)).mpr (hc i)
  have hy : ∀ j, ‖y j‖ ≤ 1 := fun j => by
    dsimp [y]; split
    · simp
    · rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hv)).mpr (hr j)
  obtain ⟨u, hu, eu⟩ := shear k x (by simp [x]) hx
  obtain ⟨v, fv, ev⟩ := shear k y (by simp [y]) hy
  refine ⟨u, tr v, hu, ⟨fun i j => fv.1 j i, fun i j => fv.2 j i⟩, ?_⟩
  have eq (i j : ι) : (u * m * tr v).val i j =
      (m.val i j - x i * m.val k j) - (m.val i k - x i * m.val k k) * y j := by
    have e : (tr v).val = v.valᵀ := rfl
    rw [Units.val_mul, Units.val_mul, e, eu, ev, transpose_sub, transpose_one, mul_sub, mul_one,
      Matrix.sub_apply, col_tr, sub_mul, one_mul, Matrix.sub_apply, Matrix.sub_apply, col_mul, col_mul]
  intro i hi j hij
  rw [eq, eq]
  by_cases hik : i = k
  · subst i
    simp [x, y, Ne.symm hij, div_mul_cancel₀ _ hv, mul_div_cancel₀ _ hv]
  · have hiso := hi.resolve_left hik
    obtain ⟨h₁, h₂⟩ := hiso k hik
    obtain ⟨h₃, h₄⟩ := hiso j hij
    simp [h₁, h₂, h₃, h₄, x, y]

private lemma swap (m : GL ι K) (k r : ι) :
    ∃ u, Fee u 0 ∧ ∀ i j, (u * m).val i j = m.val (Equiv.swap k r i) j := by
  let s := Equiv.swap k r
  let p : Matrix ι ι K := .of fun i j => if s i = j then 1 else 0
  have mul (a : Matrix ι ι K) (i j) : (p * a) i j = a (s i) j := by
    simp [p, mul_apply, ite_mul]
  have sq : p * p = 1 := by
    ext i j
    rw [mul]
    simp [p, s, one_apply]
  have hb : ∀ i j, ‖p i j‖ ≤ exp 0 := fun i j => by
    by_cases h : s i = j <;> simp [p, h]
  exact ⟨⟨p, p, sq, sq⟩, ⟨hb, hb⟩, mul m.val⟩

variable [IsUltrametricDist K]

private lemma improve (m : GL ι K)
    (h : ¬ ∀ i j : ι, i ≠ j → m.val i j = 0) :
    ∃ u v k, Fee u 0 ∧ Fee v 0 ∧ ¬iso m k ∧
      ∀ i, i = k ∨ iso m i → iso (u * m * v) i := by
  classical
  push Not at h
  obtain ⟨i, j, ne, nz⟩ := h
  let bad := Finset.univ.filter fun p : ι × ι => ¬iso m p.2
  have mem (a b) : (a, b) ∈ bad ↔ ¬iso m b := by simp [bad]
  have bij : (i, j) ∈ bad := (mem ..).mpr fun g => nz (g i ne.symm).2
  obtain ⟨⟨r, k⟩, hb, hm⟩ := bad.exists_max_image (fun p => ‖m.val p.1 p.2‖) ⟨_, bij⟩
  have nz' : m.val r k ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr nz).trans_le (hm _ bij))
  have bk := (mem ..).mp hb
  have br : ¬iso m r := fun g =>
    if e : r = k then bk (e ▸ g) else nz' (g k e).1
  obtain ⟨w, hw, eq⟩ := swap m k r
  have row (a) : (w * m).val k a = m.val r a := by rw [eq, Equiv.swap_apply_left]
  have hc (a) : ‖(w * m).val a k‖ ≤ ‖(w * m).val k k‖ := by
    rw [row k, eq]
    exact hm (_, k) ((mem ..).mpr bk)
  have hr (a) : ‖(w * m).val k a‖ ≤ ‖(w * m).val k k‖ := by
    rw [row a, row k]
    by_cases g : iso m a
    · have ar : a ≠ r := by rintro rfl; contradiction
      rw [(g r ar).2, norm_zero]
      exact norm_nonneg _
    exact hm (r, a) ((mem ..).mpr g)
  obtain ⟨u, v, hu, hv, hz⟩ := clean (w * m) k (by rwa [row]) hc hr
  refine ⟨u * w, v, k, hu.prod hw, hv, bk, fun a g => ?_⟩
  rw [mul_assoc u w m]
  apply hz
  refine g.imp_right fun h b e => ?_
  have ak : a ≠ k := by rintro rfl; contradiction
  have ar : a ≠ r := by rintro rfl; contradiction
  have ea := Equiv.swap_apply_of_ne_of_ne ak ar
  rw [eq, eq, ea]
  have eb := (Equiv.swap k r).injective.ne e
  rw [ea] at eb
  exact ⟨(h b e).1, (h _ eb).2⟩

theorem diagonalize (a : GL ι K) :
    ∃ u v, Fee u 0 ∧ Fee v 0 ∧ ∀ i j : ι, i ≠ j → (u * a * v).val i j = 0 := by
  classical
  let good (s : Finset ι) := ∃ u v, Fee u 0 ∧ Fee v 0 ∧ ∀ i ∈ s, iso (u * a * v) i
  let c := Finset.univ.filter good
  have mem (s) : s ∈ c ↔ good s := by simp [c]
  have he : (∅ : Finset ι) ∈ c :=
    (mem _).mpr ⟨1, 1, .one, .one, by simp⟩
  obtain ⟨s, hs, hmax⟩ := c.exists_max_image Finset.card ⟨_, he⟩
  obtain ⟨u, v, hu, hv, h⟩ := (mem _).mp hs
  refine ⟨u, v, hu, hv, ?_⟩
  by_contra e
  obtain ⟨x, y, k, hx, hy, hk, hz⟩ := improve (u * a * v) e
  have hi : insert k s ∈ c := by
    refine (mem _).mpr ⟨x * u, v * y, hx.prod hu, hv.prod hy, fun i hi => ?_⟩
    simpa only [mul_assoc] using hz i ((Finset.mem_insert.mp hi).imp_right (h i))
  have hc := hmax _ hi
  have ko : k ∉ s := fun hh => hk (h k hh)
  rw [Finset.card_insert_of_notMem ko] at hc
  exact Nat.not_succ_le_self _ hc

end Pivot

def price (a : GL ι K) : ℝ := -log ‖a.val.det‖

lemma det_ne (a : GL ι K) : a.val.det ≠ 0 :=
  (GeneralLinearGroup.det a).ne_zero

lemma price_mul (a a' : GL ι K) : price (a * a') = price a + price a' := by
  rw [price, Units.val_mul, det_mul, norm_mul,
    log_mul (norm_ne_zero_iff.mpr (det_ne a)) (norm_ne_zero_iff.mpr (det_ne a'))]
  exact neg_add ..

lemma price_inv (a : GL ι K) : price a⁻¹ = -price a := by
  have h := price_mul a a⁻¹
  rw [mul_inv_cancel, show price (1 : GL ι K) = 0 by simp [price]] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma Fee.neg_price [IsUltrametricDist K] (h : Fee a b) :
    -price a ≤ Fintype.card ι * b := by
  rw [price, neg_neg]
  exact (log_le_iff_le_exp (norm_pos_iff.mpr (det_ne a))).mpr (Gauge.norm_det_le _ h.1)

lemma Fee.price_le [IsUltrametricDist K] (h : Fee a b) :
    |price a| ≤ Fintype.card ι * b := by
  have h1 := h.inv.neg_price
  rw [price_inv, neg_neg] at h1
  exact abs_le.mpr ⟨neg_le.mp h.neg_price, h1⟩

lemma Fee.zero [IsUltrametricDist K] (h : Fee a 0) : price a = 0 := by
  simpa using h.price_le

/-- An unordered Smith form. -/
structure Split (a : GL ι K) where
  u : GL ι K
  v : GL ι K
  d : GL ι K
  left : Fee u 0
  right : Fee v 0
  diag (i j) : i ≠ j → d.val i j = 0
  eqn : a = u * d * v

def split [IsUltrametricDist K] (a : GL ι K) : Split a :=
  Classical.choice (by
    obtain ⟨u, v, hu, hv, h⟩ := diagonalize a
    exact ⟨⟨u⁻¹, v⁻¹, u * a * v, hu.inv, hv.inv, h, by simp [mul_assoc]⟩⟩)

namespace Split

variable (s : Split a)

def q (i : ι) : ℝ := -log ‖s.d.val i i‖

lemma diagonal : s.d.val = Matrix.diagonal (fun i => s.d.val i i) := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, s.diag i j h]

lemma left_apply (g : GL ι K) (i j : ι) :
    (s.d * g).val i j = s.d.val i i * g.val i j := by
  rw [Units.val_mul]
  conv_lhs => rw [s.diagonal]
  rw [diagonal_mul]

lemma right_apply (g : GL ι K) (i j : ι) :
    (g * s.d).val i j = g.val i j * s.d.val j j := by
  rw [Units.val_mul]
  conv_lhs => rw [s.diagonal]
  rw [mul_diagonal]

lemma norm_prod (i : ι) : ‖s.d.val i i‖ * ‖(s.d⁻¹).val i i‖ = 1 := by
  rw [← norm_mul, ← s.left_apply, mul_inv_cancel, Units.val_one, one_apply_eq, norm_one]

lemma exp_neg_q (i : ι) : exp (-s.q i) = ‖s.d.val i i‖ := by
  rw [q, neg_neg]
  exact exp_log ((norm_nonneg _).lt_of_ne (left_ne_zero_of_mul_eq_one (s.norm_prod i)).symm)

lemma exp_q (i : ι) : exp (s.q i) = ‖(s.d⁻¹).val i i‖ := by
  apply mul_left_cancel₀ (exp_pos (-s.q i)).ne'
  rw [← exp_add, neg_add_cancel, exp_zero, s.exp_neg_q, s.norm_prod]

lemma bound [IsUltrametricDist K] (h : Fee a b) (i : ι) :
    |s.q i| ≤ b := by
  have h' : Fee (s.u * s.d * s.v) b := by rw [← s.eqn]; exact h
  have hd := (s.left.inv.mul h').mul s.right.inv
  rw [zero_add, add_zero, ← mul_assoc s.u⁻¹, inv_mul_cancel_left, mul_inv_cancel_right] at hd
  refine abs_le.mpr ⟨neg_le.mp (exp_le_exp.mp ?_), exp_le_exp.mp ?_⟩
  · rw [s.exp_neg_q]; exact hd.1 i i
  · rw [s.exp_q]; exact hd.2 i i

lemma sum_q [IsUltrametricDist K] : ∑ i, s.q i = price a := by
  conv_rhs => rw [s.eqn]
  rw [price_mul, price_mul, s.left.zero, s.right.zero, zero_add, add_zero, price,
    s.diagonal, det_diagonal, _root_.norm_prod, log_prod (by
      intro i hi
      rw [← s.exp_neg_q]
      exact (exp_pos _).ne'), ← Finset.sum_neg_distrib]
  rfl

end Split

end Smith

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
