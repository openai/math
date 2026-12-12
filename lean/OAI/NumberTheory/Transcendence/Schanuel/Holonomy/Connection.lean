module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Connection

/-!
# Endpoint connection

Right minus sign from moving source endpoint. All weight +1.
Moment compatibility via coefficient of a pure power word at each slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open TPower

variable {ι : Type}

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Linear part in the two formal letters. -/
def letters (n : ℕ) (c : Bool → R) : Words R n := ∑ b, c b • Series.X b

variable {n : ℕ}

lemma left_X (b) (w v : W n) :
    Series.leftMatrix (Series.X b : Words R n) w v =
      if b :: v.val = w.val then 1 else 0 := by
  rw [Series.leftMatrix_apply, Series.X, Series.W_mul_W, Series.W_apply]
  simp only [List.singleton_append, w.2, and_true]

lemma right_X (b) (w v : W n) :
    rightMatrix (Series.X b : Words R n) w v =
      if v.val ++ [b] = w.val then 1 else 0 := by
  rw [rightMatrix_apply, Series.X, Series.W_mul_W, Series.W_apply]
  simp only [w.2, and_true]

variable (c : Bool → R)

lemma left_letters (w v : W n) :
    Series.leftMatrix (letters n c) w v =
      ∑ b, if b :: v.val = w.val then c b else 0 := by
  simp only [letters, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    left_X, smul_eq_mul, mul_ite, mul_one, mul_zero]

lemma right_letters (w v : W n) :
    rightMatrix (letters n c) w v =
      ∑ b, if v.val ++ [b] = w.val then c b else 0 := by
  simp only [letters, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    right_X, smul_eq_mul, mul_ite, mul_one, mul_zero]

lemma letters_mul_cons (f : Words R n) (b) (l) (hl : l.length < n) :
    (letters n c * f) (b::l) = c b * f l := by
  have e (b) : (Bound.fin n).Allows (b :: l).length := hl
  cases b <;> simp [letters, add_mul, Series.X_mul_apply_cons _ _ _ (e _)]

variable (n)

lemma letters_nil : letters n c [] = 0 := by simp [letters]

lemma letters_map (φ : R →+* S) :
    Series.map φ (letters n c) = letters n (φ ∘ c) := by
  ext l hl
  simp [letters, Series.X, Series.W_apply, apply_ite φ]

lemma letters_smul (a : R) :
    letters n (a • c) = a • letters n c := by
  simp [letters, mul_smul, smul_add]

end

section
variable (p : Pole) (n : ℕ)
variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

def Clear (z : R) : Prop :=
  ∀ b, IsUnit (z - algebraMap ℚ R (p.emb b))

def form (z dz : R) (b : Bool) : R :=
  dz * Ring.inverse (z - algebraMap ℚ R (p.emb b))

lemma clear_iff {K : Type*} [Field K] [Algebra ℚ K] (z : K) :
    Clear p z ↔ Safe p z := by simp [Clear, Safe, sub_ne_zero]

lemma map_form (φ : R →+* S) (z dz : R) (hz : Clear p z) :
    φ ∘ form p z dz = form p (φ z) (φ dz) := by
  ext b
  simp only [Function.comp_apply, form, map_mul, ← φ.map_rat_algebraMap, ← map_sub]
  congr 1
  apply ((hz b).map φ).mul_right_inj.mp
  rw [← map_mul, Ring.mul_inverse_cancel _ (hz b), map_one,
    Ring.mul_inverse_cancel _ ((hz b).map φ)]

lemma form_smul (z dz a : R) :
    form p z (a * dz) = a • form p z dz :=
  funext fun _ => mul_assoc ..

def omega1 (x y dx dy : R) : Matrix (W n) (W n) R :=
  Series.leftMatrix (letters n (form p y dy)) -
    rightMatrix (letters n (form p x dx))

lemma map_omega1 (φ : R →+* S) (x y dx dy : R)
    (hx : Clear p x) (hy : Clear p y) :
    (omega1 p n x y dx dy).map φ = omega1 p n (φ x) (φ y) (φ dx) (φ dy) := by
  unfold omega1
  have : ∀ A B : Matrix (W n) (W n) R,
      (A - B).map φ = A.map φ - B.map φ := fun _ _ => map_sub φ.mapMatrix _ _
  simp only [this, Series.map_leftMatrix, map_rightMatrix,
    letters_map, map_form _ _ _ _ hx, map_form _ _ _ _ hy]

lemma omega1_smul (x y dx dy a : R) :
    omega1 p n x y (a * dx) (a * dy) = a • omega1 p n x y dx dy := by
  simp only [omega1, form_smul, letters_smul, map_smul, smul_sub]

lemma homog_omega1 (x y dx dy : R) :
    ShiftHomog (fun w => len w) (fun w => len w) 1 (omega1 p n x y dx dy) := by
  intro w v ne
  rw [omega1, Matrix.sub_apply, left_letters, right_letters, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right, ite_eq_right, sub_self] <;>
    exact fun e => ne (by simp [len, ← e])

variable [Fintype ι] [DecidableEq ι]

/-- Connection value on a tangent vector. -/
def omega (z dz : Coord ι → R) : Matrix (Ix n ι) (Ix n ι) R :=
  ∑ i, slot i (omega1 p n (z (i,false)) (z (i,true)) (dz (i,false)) (dz (i,true)))

lemma map_omega (φ : R →+* S) (z dz : Coord ι → R) (hz : ∀ i, Clear p (z i)) :
    (omega p n z dz).map φ = omega p n (φ ∘ z) (φ ∘ dz) := by
  unfold omega
  refine (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  change Matrix.map _ _ = _
  rw [slot_map, map_omega1 _ _ _ _ _ _ _ (hz _) (hz _)]
  rfl

lemma omega_smul (z dz : Coord ι → R) (a : R) :
    omega p n z (a • dz) = a • omega p n z dz := by
  simp only [omega, Pi.smul_apply, smul_eq_mul, omega1_smul, map_smul, Finset.smul_sum]

lemma omega_zero (z : Coord ι → R) : omega p n z 0 = 0 := by
  simpa using omega_smul p n z z 0

lemma homog_omega (z dz : Coord ι → R) :
    ShiftHomog (fun w => deg w) (fun w => deg w) 1 (omega p n z dz) := by
  intro w v ne
  rw [omega, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [slot_eq]
  split
  · rename_i e
    apply homog_omega1
    intro eq
    apply ne
    unfold deg
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun j => (len (v j) : ℤ)) _ (Finset.mem_univ i)]
    have t : ∑ x ∈ Finset.univ.erase i, (len (w x) : ℤ) =
        ∑ x ∈ Finset.univ.erase i, (len (v x) : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_erase.mp hj).1]
    rw [t, add_sub_add_right_eq_sub]
    exact eq
  · rfl

end

/-! ## Compatibility with moment connection -/

section
open PolyAction

/-- Site coordinate terms with unit sources. -/
def stem {K : Type*} [One K] (y : ι → K) : Coord ι → K :=
  fun i => if i.2 then y i.1 else 1

@[simp] lemma stem_src {K : Type*} [One K] (y : ι → K) (i) :
    stem y (i,false) = 1 := rfl
@[simp] lemma stem_tgt {K : Type*} [One K] (y : ι → K) (i) :
    stem y (i,true) = y i := rfl

variable {n d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
variable (p : Pole) (D : Derivation ℚ K K) (y : ι → K)

lemma omega1_stem (i : ι) :
    omega1 p n 1 (y i) (D 1) (D (y i)) =
      Series.leftMatrix (letters n (form p (y i) (D (y i)))) := by
  simp [omega1, form, letters]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma fac_lower (m : Mon ι d) (i : ι) (hi : 0 < m.val i) :
    fac m = m.val i * fac (JetBound.lower m i) := by
  classical
  unfold fac
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [JetBound.lower_val]
    cases e : m.val i
    · omega
    · simp [Nat.factorial_succ]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [JetBound.lower_val, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]

omit [Algebra ℚ K] in
lemma letters_mono (h : d ≤ n) (m : Mon ι d) (i : ι) (c : Bool → K) (v : Ix n ι → K) :
    fac m * (slot i (Series.leftMatrix (letters n c)) *ᵥ v) (monomialIndex h m) =
      c false * (m.val i * (deRhamMoment ι K h *ᵥ v) (JetBound.lower m i)) := by
  rw [slot_mulVec]
  rcases Nat.eq_zero_or_pos (m.val i) with e|e
  · simp [left_letters, monomialIndex, e]
  let l := JetBound.lower m i
  have hw : (monomialIndex h m i).val = false :: (monomialIndex h l i).val := by
    simp [monomialIndex, l, JetBound.lower_val]
    rw [← List.replicate_succ, Nat.sub_add_cancel e]
  have hv : Function.update (monomialIndex h m) i (monomialIndex h l i) = monomialIndex h l := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    rw [Function.update_of_ne hj]
    simp [monomialIndex, l, JetBound.lower_val, Finsupp.single_eq_of_ne hj]
  have e' (w : W n) :
      Series.leftMatrix (letters n c) (monomialIndex h m i) w =
        if w = monomialIndex h l i then c false else 0 := by
    simp [left_letters, hw, BWord.ext_iff]
  simp_rw [e', ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hv, fac_lower m i e, deRhamMoment_mulVec]
  dsimp only [l]; push_cast; ring

lemma deRhamMoment_nabla (h : d ≤ n) (v : Ix n ι → K) :
    deRhamMoment ι K h *ᵥ (D ∘ v - omega p n (stem y) (D ∘ stem y) *ᵥ v) =
      JetBound.nabla D y (deRhamMoment ι K h *ᵥ v) := by
  ext m
  rw [mulVec_sub, Pi.sub_apply, JetBound.nabla_apply, deRhamMoment_mulVec, deRhamMoment_mulVec, deRhamMoment_mulVec]
  congr 1
  · rw [D.leibniz, D.map_natCast, smul_zero, add_zero, smul_eq_mul, Function.comp_apply]
  · simp only [omega, stem_tgt, stem_src, Function.comp_apply, omega1_stem,
      sum_mulVec, Finset.sum_apply, Finset.mul_sum, letters_mono]
    simp [form, Ring.inverse_eq_inv, div_eq_mul_inv]

end

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
