module

public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.Basic

/-!
# Changing coordinates on a digit tier

Arithmetic preprocessing for p-adic frame estimates.
A basis matrix of bounded determinant valuation over a residue ring need
not be invertible. We replace its action by a permutation up to bounded-list
errors. Also, perturbing the basis at precision slightly above that valuation
amounts to an identity-mod-p coefficient change; this is triangular for
digit grades.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Recode

open Matrix

section Permutation

variable {V : Type*} [AddCommGroup V]

private def split (H : AddSubgroup V) : V ≃ (V ⧸ H) × H := by
  let q := QuotientAddGroup.mk' H
  let t : V ⧸ H → V := Quotient.out
  have qt x : q (t x) = x := Quotient.out_eq _
  refine {
    toFun := fun x => (q x, ⟨x - t (q x),
      QuotientAddGroup.eq_iff_sub_mem.mp (qt _).symm⟩)
    invFun := fun y => (y.2 : V) + t y.1
    left_inv := fun x => sub_add_cancel ..
    right_inv := ?_
  }
  rintro ⟨x, y⟩
  have hx : q (y + t x) = x := by
    have hy : q y = 0 := (QuotientAddGroup.eq_zero_iff _).mpr y.property
    rw [map_add, hy, qt, zero_add]
  exact Prod.ext hx (Subtype.ext (by change _ - t (q (y + t x)) = y; rw [hx]; simp))

variable [Finite V]

theorem near_perm (f : V →+ V) :
    ∃ e : Equiv.Perm V, (Set.range fun x => e x - f x).ncard ≤ Nat.card (V ⧸ f.range) := by
  let E₁ := (split f.ker).trans (.prodCongr
    (QuotientAddGroup.quotientKerEquivRange f).toEquiv (.refl _))
  let E₂ := (split f.range).trans (.prodComm ..)
  have h := Nat.card_congr (E₁.symm.trans E₂)
  rw [Nat.card_prod, Nat.card_prod] at h
  let g := (Finite.card_eq.mp (mul_left_cancel₀ (Nat.card_pos (α := f.range)).ne' h)).some
  refine ⟨(E₁.trans (.prodCongr (.refl _) g)).trans E₂.symm, ?_⟩
  rw [← Set.ncard_univ]
  refine (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := Quotient.out))
  rintro _ ⟨x, rfl⟩
  refine ⟨g (E₁ x).2, trivial, ?_⟩
  change _ = f x + Quotient.out (g (E₁ x).2) - f x
  rw [add_sub_cancel_left]

end Permutation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R] {M : Matrix ι ι R}

/-- Determinant multiples are in the image. -/
lemma solve {a : R} (h : M.det ∣ a) (x : ι → R) :
    ∃ y, M *ᵥ y = a • x := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨M.adjugate *ᵥ (t • x), by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul]⟩

end Ring

theorem near_perm_matrix {n : ℕ} [NeZero n] {M : Matrix ι ι (ZMod n)} {d : ℕ}
    (hd : 0 < d) (h : M.det ∣ d) :
    ∃ e : Equiv.Perm (ι → ZMod n),
      (Set.range fun x => e x - M *ᵥ x).ncard ≤ d ^ Fintype.card ι := by
  let f : (ι → ZMod n) →+ _ := ⟨⟨(M *ᵥ ·), mulVec_zero _⟩, mulVec_add M⟩
  obtain ⟨e, he⟩ := near_perm f
  let q := QuotientAddGroup.mk' f.range
  let c : (ι → Fin d) → (ι → ZMod n) := fun a i => (a i).val
  rw [← show Nat.card (ι → Fin d) = d ^ Fintype.card ι by simp]
  refine ⟨e, he.trans (Nat.card_le_card_of_surjective (q ∘ c) ?_)⟩
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  let a : ι → Fin d := fun i => ⟨(v i).val % d, Nat.mod_lt _ hd⟩
  refine ⟨a, (QuotientAddGroup.eq_iff_sub_mem.mpr ?_).symm⟩
  have e : v - c a = (d : ZMod n) • fun i => (↑((v i).val / d) : ZMod n) := by
    ext i
    change v i - (↑((v i).val % d) : ZMod n) = d * _
    rw [sub_eq_iff_eq_add, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod,
      ZMod.natCast_zmod_val]
  rw [e]
  exact solve h _

section

variable {R : Type*} [CommRing R] {M M' : Matrix ι ι R} {p : R} {d : ℕ}

/-- A matrix which is identity modulo p. -/
def Small (p : R) (T : Matrix ι ι R) : Prop := ∃ B : Matrix ι ι R, T = 1 + p • B

theorem perturb (h : M.det ∣ p ^ d) (he : ∀ i j, p ^ (d + 1) ∣ M' i j - M i j) :
    ∃ T : Matrix ι ι R, Small p T ∧ T * M = M' := by
  obtain ⟨a, ha⟩ := h
  choose f hf using he
  let B := (a • Matrix.of f) * M.adjugate
  refine ⟨1 + p • B, ⟨_, rfl⟩, ?_⟩
  unfold B
  rw [add_mul, one_mul, ← eq_sub_iff_add_eq', Matrix.smul_mul, mul_assoc, adjugate_mul,
    Matrix.mul_smul, mul_one, smul_smul M.det a,
    ← ha, smul_smul, ← pow_succ']
  ext i j
  exact (hf i j).symm

variable {T : Matrix ι ι R}

lemma Small.isUnit (ht : Small p T) (hp : IsNilpotent p) : IsUnit T := by
  obtain ⟨B, rfl⟩ := ht
  obtain ⟨n, hn⟩ := hp
  exact IsNilpotent.isUnit_one_add ⟨n, by rw [smul_pow, hn, zero_smul]⟩

omit [Fintype ι] in
lemma Small.transpose (ht : Small p T) : Small p Tᵀ := by
  obtain ⟨B, rfl⟩ := ht
  exact ⟨Bᵀ, by simp⟩

lemma Small.inv {U} (ht : Small p T) (h : T * U = 1) : Small p U := by
  obtain ⟨B, rfl⟩ := ht
  rw [add_mul, one_mul, Matrix.smul_mul] at h
  exact ⟨-(B * U), by rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, h]⟩

/-- Prefixes advance by at least one digit for the correction. -/
lemma Small.advance (ht : Small p T) {k : ℕ} {x y : ι → R}
    (h : ∀ i, p ^ k ∣ x i - y i) (i : ι) :
    p ^ (k + 1) ∣ ((T *ᵥ x) i - x i) - ((T *ᵥ y) i - y i) := by
  obtain ⟨B, rfl⟩ := ht
  simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, add_sub_cancel_left]
  rw [← Pi.sub_apply, ← smul_sub, ← mulVec_sub, pow_succ']
  exact mul_dvd_mul_left p (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _)

/-- A permutation triangular in the digit levels. -/
def Triangular (p : R) (u : Equiv.Perm (ι → R)) : Prop :=
  ∀ (k : ℕ) (x y : ι → R), (∀ i, p ^ k ∣ x i - y i) → ∀ i,
    p ^ (k + 1) ∣ (u x i - x i) - (u y i - y i)

lemma Small.triangular (ht : Small p T) (hp : IsNilpotent p) :
    ∃ u : Equiv.Perm (ι → R), Triangular p u ∧ ∀ x, u x = T *ᵥ x := by
  obtain ⟨t, rfl⟩ := ht.isUnit hp
  refine ⟨⟨fun x => t.val *ᵥ x, fun x => t.inv *ᵥ x,
    fun x => ?_, fun x => ?_⟩, fun k x y h => ht.advance h, fun _ => rfl⟩
  · simp only [mulVec_mulVec, t.inv_val, one_mulVec]
  · simp only [mulVec_mulVec, t.val_inv, one_mulVec]

end

variable {p b d : ℕ} [NeZero p]

local notation "R" => ZMod (p ^ b)

/--
For a high tier in physical coordinates, after permutation `e` from recoded
coordinates, the real shear reading along the i-th direction is the i-th
coordinate after triangular gate `u`, up to bounded-list translations.
`e` fixed by the coarse basis; `u` may vary with the exact directions.
-/
theorem recode_high (M : Matrix ι ι R) (h : M.det ∣ (p : R) ^ d) :
    ∃ e : Equiv.Perm (ι → R), ∀ M' : Matrix ι ι R,
      (∀ i j, (p : R) ^ (d + 1) ∣ M' i j - M i j) →
      ∃ u : Equiv.Perm (ι → R), Triangular (p : R) u ∧ ∀ i,
        (Set.range fun x => (M' *ᵥ e x) i - u x i).ncard ≤ (p ^ d) ^ Fintype.card ι := by
  obtain ⟨π, hπ⟩ := near_perm_matrix (pow_pos (NeZero.pos p) d)
    (M := M) (by simpa using h)
  refine ⟨π.symm, fun M' he => ?_⟩
  obtain ⟨T, ht, rfl⟩ := perturb h he
  obtain ⟨u, hu, eq⟩ := ht.triangular ⟨b, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  refine ⟨u, hu, fun i => le_trans ?_ hπ⟩
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_image_le (f := fun y => -(T *ᵥ y) i))
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨π.symm x, rfl⟩, ?_⟩
  simp only [π.apply_symm_apply, mulVec_sub, mulVec_mulVec, Pi.sub_apply, eq, neg_sub]

variable {n : ℕ}

section Read

variable {S : Type*} [CommRing S]

/-- Low shear annihilating a direction. -/
def shear (v : Fin (n + 1) → S) (x : Fin (n + 1) → S) : Fin n → S :=
  fun j => x j.succ - v j.succ * x 0

private def predict (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (i : Fin (n + 1))
    (y : Fin n → S) : Fin n → S :=
  shear (M i) (fun j => ∑ k, M (i.succAbove k) j * y k)

private lemma shear_sub_predict (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (i : Fin (n + 1))
    (h : M i 0 = 1) (x y : Fin (n + 1) → S) :
    shear (M i) (x - Mᵀ *ᵥ y) = shear (M i) x - predict M i (i.removeNth y) := by
  funext j
  simp only [predict, Pi.sub_apply, shear, mulVec, dotProduct, transpose_apply, Fin.removeNth]
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun l => M l 0 * y l) i, h]
  ring

end Read

local notation "J" => Fin (n + 1)

/--
For a low tier after permutation `e`, the i-th shear can be predicted with
bounded-list errors from the coordinates other than i after triangular gate.
-/
theorem recode_low (M : Matrix J J R) (h : M.det ∣ (p : R) ^ d) :
    ∃ e : Equiv.Perm (J → R), ∀ M' : Matrix J J R,
      (∀ i j, (p : R) ^ (d + 1) ∣ M' i j - M i j) →
      ∃ u : Equiv.Perm (J → R), Triangular (p : R) u ∧
        ∀ i, M' i 0 = 1 → ∃ g : (Fin n → R) → (Fin n → R),
          (Set.range fun x => shear (M' i) (e x) - g (i.removeNth (u x))).ncard ≤
            (p ^ d) ^ Fintype.card J := by
  obtain ⟨e, hπ⟩ := near_perm_matrix (pow_pos (NeZero.pos p) d)
    (M := Mᵀ) (by simpa using h)
  refine ⟨e, fun M' he => ?_⟩
  obtain ⟨T, ht, heq⟩ := perturb h he
  have hp : IsNilpotent (p : R) := ⟨b, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  obtain ⟨U, hi⟩ := (ht.transpose.isUnit hp).exists_right_inv
  obtain ⟨u, hu, eq⟩ := (ht.transpose.inv hi).triangular hp
  refine ⟨u, hu, fun i h0 => ⟨predict M' i, le_trans ?_ hπ⟩⟩
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_image_le (f := shear (M' i)))
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  dsimp only
  rw [← shear_sub_predict M' i h0, eq, mulVec_mulVec,
    ← heq, transpose_mul, mul_assoc, hi, mul_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Recode
