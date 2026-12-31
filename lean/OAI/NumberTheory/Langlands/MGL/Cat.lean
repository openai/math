module

public import OAI.NumberTheory.Langlands.MGL.Two

/-!
# Binary block computations via concatenated vectors

Instead of multiplying block matrices, one can let them act on concatenated vectors.
Useful especially with position permutations or triple blocks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.MGL

open Matrix

variable {a b n : ℕ} (h : a + b = n) {R : Type}

section Coordinates

def catL (h : a + b = n) (i : Fin a) := Fin.cast h (i.castAdd b)
def catR (h : a + b = n) (i : Fin b) := Fin.cast h (Fin.natAdd a i)

@[simp] theorem val_catL (i) : (catL h i).val = i.val := rfl
@[simp] theorem val_catR (i) : (catR h i).val = a + i.val := rfl

theorem coord_left (i : Fin a) : (Blocks.bin a b h).coord false i = catL h i :=
  Blocks.coord_bin_false h i

theorem coord_right (i : Fin b) : (Blocks.bin a b h).coord true i = catR h i :=
  Blocks.coord_bin_true h i

def catIdx (h : a + b = n) : Fin a ⊕ Fin b ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

@[simp] theorem catIdx_inl (i) : catIdx h (.inl i) = catL h i := rfl
@[simp] theorem catIdx_inr (i) : catIdx h (.inr i) = catR h i := rfl

@[elab_as_elim] theorem cat_cases {P : Fin n → Prop}
    (l : ∀ i, P (catL h i)) (r : ∀ i, P (catR h i)) (i) : P i := by
  obtain ⟨i|i, rfl⟩ := (catIdx h).surjective i
  exacts [l _, r _]

include h in
theorem cat_sum {S : Type*} [AddCommMonoid S] (f : Fin n → S) :
    ∑ k, f k = ∑ i, f (catL h i) + ∑ j, f (catR h j) := by
  rw [← Equiv.sum_comp (catIdx h), Fintype.sum_sum_type]
  rfl

end Coordinates

section Vector

/-- Concatenation of vectors. -/
def cat (h : a + b = n) (x : Fin a → R) (y : Fin b → R) (i : Fin n) : R :=
  Sum.elim x y ((catIdx h).symm i)

variable (x : Fin a → R) (y : Fin b → R)

@[simp] theorem cat_left (i) : cat h x y (catL h i) = x i := by
  rw [cat, ← catIdx_inl, Equiv.symm_apply_apply]; rfl

@[simp] theorem cat_right (i) : cat h x y (catR h i) = y i := by
  rw [cat, ← catIdx_inr, Equiv.symm_apply_apply]; rfl

theorem cat_ext {f g : Fin n → R} (hl : ∀ i, f (catL h i) = g (catL h i))
    (hr : ∀ i, f (catR h i) = g (catR h i)) : f = g :=
  funext (cat_cases h hl hr)

theorem cat_restrict (f : Fin n → R) : cat h (f ∘ catL h) (f ∘ catR h) = f :=
  cat_ext h (fun _ => cat_left ..) (fun _ => cat_right ..)

theorem cat_surj (f : Fin n → R) : ∃ x y, f = cat h x y :=
  ⟨_, _, (cat_restrict h f).symm⟩

theorem cat_assoc {c l m : ℕ} (hl : a + b = l) (hl' : l + c = n)
    (hm : b + c = m) (hm' : a + m = n)
    (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) :
    cat hl' (cat hl x y) z = cat hm' x (cat hm y z) := by
  apply cat_ext hl'
  · intro i
    rw [cat_left]
    induction i using cat_cases hl with
    | l i =>
      have : catL hl' (catL hl i) = catL hm' i := Fin.ext rfl
      rw [cat_left, this, cat_left]
    | r i =>
      have : catL hl' (catR hl i) = catR hm' (catL hm i) := Fin.ext rfl
      rw [cat_right, this, cat_right, cat_left]
  · intro i
    have : catR hl' i = catR hm' (catR hm i) := by ext; simp [← add_assoc, hl]
    rw [cat_right, this, cat_right, cat_right]

theorem cat_zero [Zero R] : cat (R := R) h 0 0 = 0 :=
  cat_ext h (fun _ => cat_left ..) (fun _ => cat_right ..)

theorem cat_add [Add R] (u : Fin a → R) (v : Fin b → R) :
    cat h x y + cat h u v = cat h (x + u) (y + v) := by
  apply cat_ext h <;> simp

theorem cat_dotProduct [AddCommMonoid R] [Mul R] (u : Fin a → R) (v : Fin b → R) :
    cat h x y ⬝ᵥ cat h u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  unfold dotProduct
  rw [cat_sum h]
  simp

end Vector

section Action

variable [CommRing R] (x : Fin a → R) (y : Fin b → R)

local notation "s" => Blocks.bin a b h

theorem mulVec_cat (A : Matrix (Fin n) (Fin n) R) :
    A *ᵥ cat h x y = cat h
      ((s).slice A false false *ᵥ x + (s).slice A false true *ᵥ y)
      ((s).slice A true false *ᵥ x + (s).slice A true true *ᵥ y) := by
  apply cat_ext h
  · intro i
    rw [cat_left, Pi.add_apply]
    simp only [mulVec, dotProduct]
    rw [cat_sum h]
    simp only [cat_left, cat_right, Blocks.slice_apply, coord_left, coord_right]
  · intro i
    rw [cat_right, Pi.add_apply]
    simp only [mulVec, dotProduct]
    rw [cat_sum h]
    simp only [cat_left, cat_right, Blocks.slice_apply, coord_left, coord_right]

theorem block₂_mulVec_cat (d : MGL a R × MGL b R) :
    (block₂ a b h d).val *ᵥ cat h x y = cat h (d.1.val *ᵥ x) (d.2.val *ᵥ y) := by
  rw [mulVec_cat, slice_block₂_ul, slice_block₂_ur, slice_block₂_ll, slice_block₂_lr,
    zero_mulVec, zero_mulVec, add_zero, zero_add]

theorem rad₂_mulVec_cat (B : Matrix (Fin a) (Fin b) R) :
    (rad₂ a b h B).val *ᵥ cat h x y = cat h (x + B *ᵥ y) y := by
  rw [mulVec_cat, slice_rad₂_ul, slice_rad₂_ur, slice_rad₂_ll, slice_rad₂_lr, one_mulVec,
    one_mulVec, zero_mulVec, zero_add]


theorem cat_vecMul (A : Matrix (Fin n) (Fin n) R) :
    cat h x y ᵥ* A = cat h
      (x ᵥ* (s).slice A false false + y ᵥ* (s).slice A true false)
      (x ᵥ* (s).slice A false true + y ᵥ* (s).slice A true true) := by
  rw [← mulVec_transpose, mulVec_cat]
  simp only [Blocks.slice_transpose, mulVec_transpose]

theorem cat_vecMul_block₂ (d : MGL a R × MGL b R) :
    cat h x y ᵥ* (block₂ a b h d).val = cat h (x ᵥ* d.1.val) (y ᵥ* d.2.val) := by
  rw [cat_vecMul, slice_block₂_ul, slice_block₂_ur, slice_block₂_ll, slice_block₂_lr,
    vecMul_zero, vecMul_zero, add_zero, zero_add]

theorem cat_vecMul_rad₂ (B : Matrix (Fin a) (Fin b) R) :
    cat h x y ᵥ* (rad₂ a b h B).val = cat h x (x ᵥ* B + y) := by
  rw [cat_vecMul, slice_rad₂_ul, slice_rad₂_ur, slice_rad₂_ll, slice_rad₂_lr, vecMul_one,
    vecMul_one, vecMul_zero, add_zero]

theorem ext_mulVec_cat {A B : MGL n R}
    (he : ∀ x y, A.val *ᵥ cat h x y = B.val *ᵥ cat h x y) : A = B := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun z => ?_)
  obtain ⟨x, y, rfl⟩ := cat_surj h z
  exact he x y

end Action

section Matrix

variable {ι : Type}

/-- Vertical concatenation. -/
def vcat (h : a + b = n) (A : Matrix (Fin a) ι R) (B : Matrix (Fin b) ι R) :
    Matrix (Fin n) ι R := Matrix.of (cat h A B)

/-- Horizontal concatenation. -/
def hcat (h : a + b = n) (A : Matrix ι (Fin a) R) (B : Matrix ι (Fin b) R) :
    Matrix ι (Fin n) R := (vcat h Aᵀ Bᵀ)ᵀ

section Vertical
variable (A : Matrix (Fin a) ι R) (B : Matrix (Fin b) ι R)

@[simp] theorem vcat_top (i) : vcat h A B (catL h i) = A i := cat_left h A B i

@[simp] theorem vcat_bot (i) : vcat h A B (catR h i) = B i := cat_right h A B i

theorem vcat_mulVec [CommRing R] [Fintype ι] (x : ι → R) :
    vcat h A B *ᵥ x = cat h (A *ᵥ x) (B *ᵥ x) := by
  apply cat_ext h <;> simp [mulVec]

theorem vecMul_vcat [CommRing R] (x : Fin a → R) (y : Fin b → R) :
    cat h x y ᵥ* vcat h A B = x ᵥ* A + y ᵥ* B := by
  funext i
  simp only [vecMul, dotProduct, Pi.add_apply]
  rw [cat_sum h]
  simp

end Vertical

variable (A : Matrix ι (Fin a) R) (B : Matrix ι (Fin b) R)

@[simp] theorem hcat_left (i j) : hcat h A B i (catL h j) = A i j :=
  congrFun (vcat_top h Aᵀ Bᵀ j) i

@[simp] theorem hcat_right (i j) : hcat h A B i (catR h j) = B i j :=
  congrFun (vcat_bot h Aᵀ Bᵀ j) i

theorem vecMul_hcat [CommRing R] [Fintype ι] (x : ι → R) :
    x ᵥ* hcat h A B = cat h (x ᵥ* A) (x ᵥ* B) := by
  rw [hcat, vecMul_transpose, vcat_mulVec, mulVec_transpose, mulVec_transpose]

theorem hcat_mulVec [CommRing R] (x : Fin a → R) (y : Fin b → R) :
    hcat h A B *ᵥ cat h x y = A *ᵥ x + B *ᵥ y := by
  rw [hcat, mulVec_transpose, vecMul_vcat, vecMul_transpose, vecMul_transpose]

end Matrix

end OAI.NumberTheory.Langlands.MGL
