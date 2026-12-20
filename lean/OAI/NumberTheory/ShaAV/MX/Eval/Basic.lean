module

public import OAI.NumberTheory.ShaAV.MX.Eval.Defs
public import OAI.NumberTheory.ShaAV.Inf.Fraction
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Laws for frame evaluation
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open Classical

section

variable {X : PV} {α : Type*} {d : ℕ} {F : α → X → ℂ}

lemma prod_forms_mem (s : Finset α) (h : ∀ i ∈ s, F i ∈ X.forms d) :
    ∏ i ∈ s, F i ∈ X.forms (d * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using X.one_mem
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add, mul_one, add_comm]
    exact X.mul_mem h.1 (ih h.2)

lemma prod_form {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (p : X.Inf R) (s : Finset α) (h : ∀ i ∈ s, F i ∈ X.forms d) :
    p.form (d * s.card) (∏ i ∈ s, F i) = ∏ i ∈ s, p.form d (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      mul_add, mul_one, add_comm, p.form_mul h.1 (prod_forms_mem s h.2), ih h.2]

end

variable (X : AV)

/-- A coordinate pulled back from downstairs. -/
def down (l : ℕ) (i : X.ι) (x : X) : ℂ :=
  X.normer (2 ^ l) x * X.coord ((2 ^ l : ℕ) • x) i

lemma frame_eq (b : X.ι → ℂ) (l : ℕ) :
    frame X b l = ∑ i, b i • down X l i := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, down, smul_eq_mul, frame, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma atom_eq {l m n : ℕ} (a : Atom X l m n) :
    atom X l m n a =
      (∏ i, X.var (a.1 i)) * (∏ i, down X l (a.2 i)) := by
  ext x
  simp only [atom, Pi.mul_apply, Finset.prod_apply, down]

lemma natAbs_sq (l : ℕ) : ((2 : ℤ) ^ l).natAbs ^ 2 = 4 ^ l := by
  rw [Int.natAbs_pow, pow_right_comm]
  rfl

lemma zpow_smul {A : Type*} [AddGroup A] (l : ℕ) (x : A) :
    (2 ^ l : ℤ) • x = (2 ^ l : ℕ) • x := by
  rw [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]

section mem

variable [X.Standard]

lemma down_mem (l : ℕ) (i : X.ι) : down X l i ∈ X.forms (4 ^ l) := by
  unfold down
  simpa only [natAbs_sq, zpow_smul] using X.normer_mem (2 ^ l) i

lemma frame_mem (b : X.ι → ℂ) (l : ℕ) :
    frame X b l ∈ X.forms (4 ^ l) := by
  rw [frame_eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (down_mem X l i))

lemma atom_mem {l m n : ℕ} (a : Atom X l m n) :
    atom X l m n a ∈ X.forms (4 ^ l * (m + n)) := by
  rw [atom_eq, mul_add]
  apply X.mul_mem
  · simpa using prod_forms_mem Finset.univ (fun i _ => X.var_mem (a.1 i))
  · simpa using prod_forms_mem Finset.univ (fun i _ => down_mem X l (a.2 i))

lemma columns_mem {κ : Type} {l m n : ℕ} (A : Matrix (Atom X l m n) κ ℂ) (c : κ) :
    columns X A c ∈ X.forms (4 ^ l * (m + n)) :=
  Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (atom_mem X a))

end mem

variable (b : X.ι → ℂ) (l J : ℕ) {σ : Type*} (t : X.Arc σ)

lemma frameEval_zero : frameEval X b l J t 0 = 0 := by
  rw [frameEval, t.form_zero, zero_mul]

variable {f g : X → ℂ}

lemma frameEval_add
    (hf : f ∈ X.forms (4 ^ l * J)) (hg : g ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (f + g) =
      frameEval X b l J t f + frameEval X b l J t g := by
  simp only [frameEval, t.form_add hf hg, add_mul]

lemma frameEval_sum {α : Type*} (s : Finset α) {F : α → X → ℂ}
    (h : ∀ a ∈ s, F a ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (∑ a ∈ s, F a) =
      ∑ a ∈ s, frameEval X b l J t (F a) := by
  simp only [frameEval, t.form_sum s h, Finset.sum_mul]

lemma frameEval_smul (c : ℂ) (hf : f ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (c • f) = c • frameEval X b l J t f := by
  simp only [frameEval, t.form_smul c hf, smul_mul_assoc]

lemma frameEval_mul {J J' : ℕ}
    (hf : f ∈ X.forms (4 ^ l * J)) (hg : g ∈ X.forms (4 ^ l * J')) :
    frameEval X b l (J + J') t (f * g) =
      frameEval X b l J t f * frameEval X b l J' t g := by
  simp only [frameEval, mul_add, t.form_mul hf hg, pow_add]
  exact mul_mul_mul_comm _ _ _ _

lemma frameEval_columns [X.Standard] {κ : Type} {m n : ℕ}
    (A : Matrix (Atom X l m n) κ ℂ) (c : κ) :
    frameEval X b l (m+n) t (columns X A c) =
      ∑ a, A a c • frameEval X b l (m+n) t (atom X l m n a) := by
  unfold columns
  rw [frameEval_sum]
  · exact Finset.sum_congr rfl fun a _ => frameEval_smul X _ _ _ _ _ (atom_mem X a)
  · exact fun a _ => Submodule.smul_mem _ _ (atom_mem X a)

lemma form_frame_unit [X.Standard]
    (h : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • t.base) ≠ 0) :
    IsUnit (t.form (4 ^ l) (frame X b l)) := by
  rw [t.unit_form]
  exact mul_ne_zero (X.normer_ne_zero _ _) h

lemma series_inverse (F : MvPowerSeries σ ℂ) :
    Ring.inverse F = F⁻¹ := by
  by_cases h : F.constantCoeff = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h]
    exact Ring.inverse_non_unit _ (by rw [Aug.isUnit_iff, Aug.res_series]; exact not_not_intro h)
  · rw [MvPowerSeries.eq_inv_iff_mul_eq_one h]
    exact Ring.inverse_mul_cancel F (Aug.unit h)

lemma frameEval_map {τ : Type*} (φ : MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries τ ℂ)
    (f : X → ℂ) :
    frameEval X b l J (t.map φ) f = φ (frameEval X b l J t f) := by
  simp only [frameEval, t.map_form, map_mul, map_pow, ← series_inverse, Aug.map_inverse]

end SAV.MX
