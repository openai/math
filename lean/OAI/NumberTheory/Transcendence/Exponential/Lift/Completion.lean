module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum

/-!
# The completed polynomial register

We implement the completion in P4 § “An equivariant lift of the probes”.
On variables `y,z` (“lower”, “central”), use a high degree cutoff
and box individual degrees in `z`. Complete with an inert, low
relative dimension summand, so basis vectors have product layout:
an arbitrary y monomial (degree up to the cutoff) paired with
an arbitrary z monomial in the box.

`Book.act` is the representation of triangular affines
`(y,z) ↦ (Ay+u, ℓy + t z + v)` on this register (dual to pullback,
plus the identity on the completion). The basic operations
are linear transport `H`, shears `X`, translations `Y,Z` and
central grading operator `scale`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open PolyAction MvPolynomial Matrix

structure Book where
  σ : Type
  τ : Type
  [finY : Fintype σ]
  [finZ : Fintype τ]
  [decY : DecidableEq σ]
  [decZ : DecidableEq τ]
  d : ℕ
  m : ℕ
  [pos : NeZero m]

namespace Book

attribute [instance] finY finZ decY decZ pos

variable (b : Book)

abbrev Lower := Mon b.σ b.d
abbrev Pages := b.τ → Fin b.m
abbrev Leaf := b.Lower × b.Pages

def powers (p : b.Leaf) : b.σ ⊕ b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1.val fun i => (p.2 i).val)

def wt (z : b.Pages) := ∑ i, (z i).val

@[simp] lemma powers_inl (p : b.Leaf) (i) : b.powers p (.inl i) = p.1.val i := rfl
@[simp] lemma powers_inr (p : b.Leaf) (i) : b.powers p (.inr i) = (p.2 i).val := rfl

lemma powers_injective : Function.Injective b.powers := by
  intro p q h
  refine Prod.ext (Mon.ext (Finsupp.ext fun i => ?_)) (funext fun i => Fin.ext ?_)
  · rw [← powers_inl, ← powers_inl, h]
  · rw [← powers_inr, ← powers_inr, h]

lemma degree_powers (p : b.Leaf) :
    (b.powers p).degree = p.1.val.degree + b.wt p.2 := by
  simp [Finsupp.degree_eq_sum, wt, Fintype.sum_sum_type]

lemma powers_surj (a : b.σ ⊕ b.τ →₀ ℕ) (ha : a.degree ≤ b.d)
    (hm : ∀ i, a (.inr i) < b.m) : a ∈ Set.range b.powers := by
  let a' : b.σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a (.inl i)
  have hae : a'.degree ≤ b.d := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at ha
    exact le_trans (Nat.le_add_right ..) ha
  exact ⟨(⟨a', hae⟩, fun i => ⟨_, hm i⟩), Finsupp.ext fun i => by cases i <;> rfl⟩

abbrev Good (p : b.Leaf) := (b.powers p).degree ≤ b.d

/-- Weight including zero on the completion. -/
def weight (p : b.Leaf) := if b.Good p then b.wt p.2 else 0

section Operations

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (A : Matrix b.σ b.σ R) (ℓ : Matrix b.τ b.σ R)
  (t : R) (u : b.σ → R) (v : b.τ → R)

def lin : Matrix (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) R :=
  fromBlocks A 0 ℓ (t • 1)

def raw : Matrix b.Leaf b.Leaf R :=
  subMat b.powers b.powers (affine (b.lin A ℓ t) (Sum.elim u v))

def act : Matrix b.Leaf b.Leaf R :=
  .of fun p q => if b.Good p then b.raw A ℓ t u v p q else (1 : Matrix _ _ R) p q

lemma support {p : b.Leaf} (hp : b.Good p) :
    ∀ n ∈ (monoEval (b.powers p) (affine (b.lin A ℓ t) (Sum.elim u v))).support,
      n.degree ≤ b.d ∧ n ∈ Set.range b.powers := by
  intro n hn
  let r (a c : b.σ ⊕ b.τ →₀ ℕ) :=
    c.degree ≤ a.degree ∧ ∀ i, c (.inr i) ≤ a (.inr i)
  have h : r (b.powers p) n := by
    refine mem_support_monoEval_affine_rel r (by simp [r]) ?_ ?_ (by simp [r]) hn
    · rintro a a' c c' ⟨ha, hc⟩ ⟨ha', hc'⟩
      exact ⟨by simpa using add_le_add ha ha', fun i => add_le_add (hc i) (hc' i)⟩
    · refine fun i j hij => ⟨by simp, ?_⟩
      cases j with
      | inl => simp [Finsupp.single_apply]
      | inr j =>
        have : i = Sum.inr j := by
          cases i <;> contrapose! hij <;> simp_all [lin, one_apply]
        simp [this]
  have hd := h.1.trans hp
  exact ⟨hd, b.powers_surj _ hd fun i =>
    (h.2 i).trans_lt (by rw [powers_inr]; exact (p.2 i).isLt)⟩

lemma act_good {p : b.Leaf} (hp : b.Good p) (q) :
    b.act A ℓ t u v p q = b.raw A ℓ t u v p q := ite_eq_left hp

lemma act_bad {p : b.Leaf} (hp : ¬ b.Good p) (q) :
    b.act A ℓ t u v p q = (1 : Matrix _ _ R) p q := ite_eq_right hp

section Comp

variable (A' : Matrix b.σ b.σ R) (ℓ' : Matrix b.τ b.σ R)
  (t' : R) (u' : b.σ → R) (v' : b.τ → R)

lemma lin_mul :
    b.lin A ℓ t * b.lin A' ℓ' t' =
    b.lin (A * A') (ℓ * A' + t • ℓ') (t * t') := by
  simp [lin, fromBlocks_multiply, smul_smul]
  rw [mul_comm t]

lemma lin_comp :
    b.lin A ℓ t *ᵥ Sum.elim u' v' + Sum.elim u v =
    Sum.elim (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  funext i
  cases i <;> simp [lin, fromBlocks_mulVec, Function.comp_def, smul_mulVec]

lemma raw_mul {p : b.Leaf} (hp : b.Good p) (q) :
    (b.raw A ℓ t u v * b.raw A' ℓ' t' u' v') p q =
    b.raw (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) p q := by
  unfold raw
  rw [subMat_mul_apply_of_support b.powers_injective
    (fun n hn => (b.support _ _ _ _ _ hp n hn).2)]
  simp_rw [bind₁_affine_affine, lin_mul, lin_comp]

lemma act_mul :
    b.act A ℓ t u v * b.act A' ℓ' t' u' v' =
    b.act (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  ext p q
  by_cases hp : b.Good p
  · rw [act_good _ _ _ _ _ _ hp, ← raw_mul _ _ _ _ _ _ _ _ _ _ _ hp, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_good _ _ _ _ _ _ hp]
    by_cases hk : b.raw A ℓ t u v p k = 0
    · simp [hk]
    rw [act_good _ _ _ _ _ _ (show b.Good k from
      (b.support A ℓ t u v hp _ (mem_support_iff.mpr hk)).1)]
  · rw [mul_apply]
    simp [b.act_bad _ _ _ _ _ hp, one_apply]

end Comp

lemma lin_one : b.lin (1 : Matrix _ _ R) 0 1 = 1 := by
  simp [lin]

lemma act_one : b.act (1 : Matrix _ _ R) 0 1 0 0 = 1 := by
  have he : Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 := funext fun i => by cases i <;> rfl
  ext p q
  simp [act, raw, he, lin_one, subMat_X _ b.powers_injective]

lemma map_lin (φ : R →+* S) :
    (b.lin A ℓ t).map φ = b.lin (A.map φ) (ℓ.map φ) (φ t) := by
  ext i j
  cases i <;> cases j <;> simp [lin, one_apply]
  split_ifs <;> simp

lemma map_raw (φ : R →+* S) :
    (b.raw A ℓ t u v).map φ =
    b.raw (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  have he : φ ∘ Sum.elim u v = Sum.elim (φ ∘ u) (φ ∘ v) :=
    funext fun i => by cases i <;> rfl
  simp_rw [raw, map_subMat, map_affine, map_lin, he]

lemma map_act (φ : R →+* S) :
    (b.act A ℓ t u v).map φ =
    b.act (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  ext p q
  simp only [act, Matrix.map_apply, of_apply]
  split_ifs
  · exact congrFun (congrFun (b.map_raw A ℓ t u v φ) p) q
  · simp [one_apply]

def H := b.act A 0 1 0 0
def X := b.act 1 ℓ 1 0 0
def Y := b.act 1 0 1 u 0
def Z := b.act 1 0 1 0 v
def scale := b.act 1 0 t 0 0

@[simp] lemma H_one : b.H (1 : Matrix b.σ b.σ R) = 1 :=
  b.act_one

lemma H_mul (A' : Matrix b.σ b.σ R) :
    b.H A * b.H A' = b.H (A * A') := by
  simp [H, act_mul]

lemma map_H (φ : R →+* S) :
    (b.H A).map φ = b.H (A.map φ) := by
  simp [H, map_act, Function.comp_def]
  rfl

@[simp] lemma X_zero : b.X (0 : Matrix b.τ b.σ R) = 1 :=
  b.act_one

lemma X_mul (ℓ' : Matrix b.τ b.σ R) :
    b.X ℓ * b.X ℓ' = b.X (ℓ + ℓ') := by
  simp [X, act_mul]

lemma map_X (φ : R →+* S) :
    (b.X ℓ).map φ = b.X (ℓ.map φ) := by
  simp [X, map_act, Function.comp_def]
  rfl

@[simp] lemma Y_zero : b.Y (0 : b.σ → R) = 1 :=
  b.act_one

lemma Y_mul (u' : b.σ → R) :
    b.Y u * b.Y u' = b.Y (u + u') := by
  simp [Y, act_mul, add_comm]

lemma map_Y (φ : R →+* S) :
    (b.Y u).map φ = b.Y (φ ∘ u) := by
  simp [Y, map_act, Function.comp_def]
  rfl

@[simp] lemma Z_zero : b.Z (0 : b.τ → R) = 1 :=
  b.act_one

lemma Z_mul (v' : b.τ → R) :
    b.Z v * b.Z v' = b.Z (v + v') := by
  simp [Z, act_mul, add_comm]

lemma map_Z (φ : R →+* S) :
    (b.Z v).map φ = b.Z (φ ∘ v) := by
  simp [Z, map_act, Function.comp_def]
  rfl

@[simp] lemma scale_one : b.scale (1 : R) = 1 :=
  b.act_one

lemma scale_mul (t' : R) :
    b.scale t * b.scale t' = b.scale (t * t') := by
  simp [scale, act_mul]

lemma map_scale (φ : R →+* S) :
    (b.scale t).map φ = b.scale (φ t) := by
  simp [scale, map_act, Function.comp_def]
  rfl

lemma X_H : b.X ℓ * b.H A = b.H A * b.X (ℓ * A) := by
  simp [X, H, act_mul]

lemma H_Y : b.H A * b.Y u = b.Y (A *ᵥ u) * b.H A := by
  simp [Y, H, act_mul]

lemma X_Y :
    b.X ℓ * b.Y u = b.Y u * b.X ℓ * b.Z (ℓ *ᵥ u) := by
  simp [X, Y, Z, act_mul]

lemma Z_X : b.Z v * b.X ℓ = b.X ℓ * b.Z v := by
  simp [Z, X, act_mul]

lemma Z_Y : b.Z v * b.Y u = b.Y u * b.Z v := by
  simp [Z, Y, act_mul]

lemma Z_H : b.Z v * b.H A = b.H A * b.Z v := by
  simp [Z, H, act_mul]

lemma scale_X : b.scale t * b.X ℓ = b.X (t • ℓ) * b.scale t := by
  simp [scale, X, act_mul]

lemma scale_Y : b.scale t * b.Y u = b.Y u * b.scale t := by
  simp [scale, Y, act_mul]

lemma scale_H : b.scale t * b.H A = b.H A * b.scale t := by
  simp [scale, H, act_mul]

lemma scale_Z : b.scale t * b.Z v = b.Z (t • v) * b.scale t := by
  simp [scale, Z, act_mul]

lemma scale_eq : b.scale t = diagonal fun p => t ^ b.weight p := by
  ext p q
  rw [scale, diagonal_apply]
  by_cases hp : b.Good p
  · have hl : b.lin 1 0 t = diagonal (Sum.elim (fun _ => 1) fun _ => t) := by
      ext i j
      cases i <;> cases j <;> simp [lin, diagonal_apply, one_apply]
    rw [b.act_good _ _ _ _ _ hp, raw, subMat_apply, hl,
        show Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 by ext i; cases i <;> rfl,
        monoEval_affine_diagonal, coeff_monomial_apply, weight, ite_eq_left hp]
    simp [b.powers_injective.eq_iff, monoEval_prod, Fintype.prod_sum_type,
      Finset.prod_pow_eq_pow_sum, wt]
  · rw [b.act_bad _ _ _ _ _ hp, weight, ite_eq_right hp, pow_zero, one_apply]

/-- On rows not belonging to the completion, a z translation factors
across central cells. -/
lemma Z_good {p : b.Leaf} (hp : b.Good p) (q : b.Leaf) :
    b.Z v p q = (1 : Matrix _ _ R) p.1 q.1 *
      ∏ i, (((p.2 i).val.choose (q.2 i).val : R) *
        v i ^ ((p.2 i).val - (q.2 i).val)) := by
  have h :=
    coeff_monoEval_affine_shift_prod (0 : b.σ → R) p.1.val q.1.val
  change affMat b.d 1 0 p.1 q.1 = _ at h
  rw [affMat_one] at h
  rw [Z, b.act_good _ _ _ _ _ hp, raw, subMat_apply, lin_one,
    coeff_monoEval_affine_shift_prod, Fintype.prod_sum_type, h]
  rfl

end Operations

section Complexity

lemma totalDegree_H_le {R I : Type*} [CommSemiring R] {r : ℕ}
    {A : Matrix b.σ b.σ (MvPolynomial I R)} (hA : ∀ i j, (A i j).totalDegree ≤ r) (p q) :
    (b.H A p q).totalDegree ≤ b.d * r := by
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (totalDegree_subMat_le _ _ (d := r) (fun i => ?_) _ _).trans
      (Nat.mul_le_mul_right _ hp)
    refine coeff_affine_prop (fun p => totalDegree p ≤ r) (by simp) (fun j => ?_)
      (by cases i <;> simp)
    cases i <;> cases j <;> simp [lin, hA, one_apply]
    split_ifs <;> simp
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp

lemma norm_H_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {r : ℝ} (hr : 1 ≤ r)
    {A : Matrix b.σ b.σ R} (hA : ∀ i j, ‖A i j‖ ≤ r) (p q) :
    ‖b.H A p q‖ ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) ^ b.d := by
  have hr0 := zero_le_one.trans hr
  have hbase : 1 ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hr
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (norm_subMat_le (zero_le_one.trans hbase)
      (norm_affine_le (fun i j => ?_) (fun i => by cases i <;> simp [hr0])) _ _ _ _).trans
      (pow_le_pow_right₀ hbase hp)
    cases i <;> cases j <;> simp [lin, one_apply, hA, hr0]
    split_ifs <;> simp [hr, hr0]
  · refine le_trans ?_ (one_le_pow₀ hbase)
    rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp

end Complexity

section Waste

open Fintype

lemma wt_le (z : b.Pages) : b.wt z ≤ card b.τ * b.m :=
  (Finset.sum_le_sum (fun i _ => (z i).isLt.le)).trans (by simp)

private lemma shell (d k z : ℕ) (hz : z ≤ d) :
    ((d+k).choose k - (d-z+k).choose k) * d ≤
      z * k * (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d+k.succ).choose k.succ ≤
        (d-z+k.succ).choose k.succ + z * (d+k).choose k := by
      induction z with
      | zero => simp
      | succ z ih =>
        specialize ih (by omega)
        apply ih.trans
        rw [show d-z+k.succ = (d-z.succ+k.succ).succ by omega,
          Nat.choose_succ_succ, Nat.succ_mul]
        have := Nat.choose_le_choose k (show d-z.succ+k.succ ≤ d+k by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc
      _ ≤ (z * (d+k).choose k) * (d+k).succ :=
        Nat.mul_le_mul (Nat.sub_le_iff_le_add'.mpr h) (by omega)
      _ = z * ((d+k).succ * (d+k).choose k) := by ac_rfl
      _ = _ := by
        rw [Nat.succ_eq_add_one, Nat.add_one_mul_choose_eq]
        rw [add_assoc]
        ac_rfl

private lemma lower_count (z : ℕ) (hz : z ≤ b.d) :
    (card b.Lower - card (Mon b.σ (b.d-z))) * b.d ≤
      z * card b.σ * card b.Lower := by
  unfold Lower
  rw [Mon.card, Mon.card]
  exact shell _ _ z hz

lemma bad_count (hz : card b.τ * b.m ≤ b.d) :
    card {p // ¬ b.Good p} * b.d ≤
      (card b.τ * b.m * card b.σ) * card b.Leaf := by
  let z := card b.τ * b.m
  let g (m : Mon b.σ (b.d-z)) : b.Lower := ⟨m.val, m.le.trans (Nat.sub_le ..)⟩
  let f (p : Mon b.σ (b.d-z) × b.Pages) : {p // b.Good p} := ⟨(g p.1, p.2), by
    rw [Good, degree_powers]
    exact (Nat.add_le_add p.1.le (b.wt_le p.2)).trans (Nat.sub_add_cancel hz).le⟩
  have hg : Function.Injective g := fun _ _ e => Mon.ext (congrArg (@Mon.val b.σ b.d) e)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (hg (congrArg (·.val.1) e)) (congrArg (·.val.2) e)
  have h := card_le_of_injective f hf
  rw [card_subtype_compl, card_prod]
  rw [card_prod] at h
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h (card b.Lower * card b.Pages))).trans
  rw [← Nat.sub_mul, mul_right_comm, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (b.lower_count z hz)

/-- Relative dimension of the trivial completion. -/
def waste : ℝ := card {p // ¬ b.Good p} / (card b.Leaf : ℝ)

lemma waste_nonneg : 0 ≤ b.waste := by unfold waste; positivity

lemma waste_le (hd : 0 < b.d) (hz : card b.τ * b.m ≤ b.d) :
    b.waste ≤ (card b.τ * b.m * card b.σ : ℝ) / b.d := by
  unfold waste
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr card_pos) (by positivity)]
  exact_mod_cast b.bad_count hz

end Waste

private def pagesPow (z : b.Pages) : b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (z i).val

lemma H_good {R : Type*} [CommSemiring R] (A : Matrix b.σ b.σ R) {p : b.Leaf}
    (hp : b.Good p) (q) :
    b.H A p q = affMat b.d A 0 p.1 q.1 * (1 : Matrix _ _ R) p.2 q.2 := by
  rw [H, b.act_good _ _ _ _ _ hp, raw, subMat_apply]
  let f := affine (b.lin A 0 1) (Sum.elim 0 0)
  let e := sumAlgEquiv R b.σ b.τ
  have hl (i) : e (f (.inl i)) = MvPolynomial.map C (affine A 0 i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e]
  have hr (i) : e (f (.inr i)) = C (MvPolynomial.X i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e, one_apply]
  change coeff (b.powers q) (monoEval (b.powers p) f) = _
  have h :
      e (monoEval (b.powers p) f) = MvPolynomial.map C (monoEval p.1.val (affine A 0)) *
        C (monoEval (b.pagesPow p.2) MvPolynomial.X) := by
    simp only [monoEval_prod, map_mul, map_prod, map_pow, Fintype.prod_sum_type,
      powers_inl, powers_inr, hl, hr]
    rfl

  have hi : Function.Injective b.pagesPow := by
    intro z z' hz
    have hz' := Finsupp.equivFunOnFinite.symm.injective hz
    exact funext fun i => Fin.ext (congrFun hz' i)
  dsimp only [e] at h
  have he : b.powers q = q.1.val.sumElim (b.pagesPow q.2) := by
    ext i
    cases i <;> rfl
  erw [he, ← coeff_coeff_sumAlgEquiv, h, mul_comm, coeff_C_mul_apply, coeff_map_apply,
    mul_comm, coeff_C_mul_apply,
    monoEval_X, coeff_monomial_apply, affMat_apply, one_apply]
  simp [hi.eq_iff]


end Book
end OAI.NumberTheory.Transcendence.Exponential.Lift
