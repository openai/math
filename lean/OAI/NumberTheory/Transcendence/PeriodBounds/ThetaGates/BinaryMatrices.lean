module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix

/-!
# Bit matrices of the theta gate

We bound the whole group of determinant-constrained unitary normalizers,
no need for a presentation by generators. Elementary 2×2 calculations.
Related: normalized Walsh involution in higher powers of 2
(`Schanuel.GHZ.Walsh`), involution at 2
(`FlagTests/Toll` setup); here just verify unitarity etc by direct formulas
in the two-dimensional case.
-/

@[expose] public section
noncomputable section

open Set
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Complex (I)

def tip (p q : Bool) (u : ℂ) : Mat Bool :=
  Matrix.of fun i j => if i = (p ^^ j) then u * sign (q && j) else 0

lemma pauli_iff {A} :
    A ∈ pauli ↔ ∃ p q u, u^4 = 1 ∧ A = tip p q u := .rfl

lemma tip_mem (p q) {u} (h : u^4 = 1) : tip p q u ∈ pauli := ⟨p,q,u,h,rfl⟩

lemma tip_one : tip false false 1 = 1 := by
  ext : 1
  simp [tip,sign,Matrix.one_apply]

lemma mul_tip (A : Mat Bool) (p q u i j) :
    (A * tip p q u) i j = A i (p ^^ j) * (u * sign (q && j)) := by
  simp [Matrix.mul_apply,tip,mul_ite]

lemma tip_mul (p q u r s v) :
    tip p q u * tip r s v =
      tip (p ^^ r) (q ^^ s) (u * v * sign (q && r)) := by
  ext i j : 1
  rw [mul_tip]
  simp only [tip,Matrix.of_apply,Bool.xor_assoc]
  split
  · cases q <;> cases r <;> cases s <;> cases j <;> simp [sign]
  · exact zero_mul _

lemma tip_fourth (p q) {u} (h : u^4 = 1) : tip p q u ^ 4 = 1 := by
  rw [show 4 = 2*2 from rfl,pow_mul,pow_two,pow_two, tip_mul,tip_mul, ← tip_one]
  simp only [Bool.xor_self, Bool.false_and]
  congr 1
  cases q && p <;> simp [sign] <;> linear_combination h

lemma tip_unitary (p q) {u} (h : u^4 = 1) :
    tip p q u ∈ unitary (Mat Bool) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j : 1
  rw [Matrix.star_eq_conjTranspose,mul_tip,Matrix.conjTranspose_apply,tip,
    Matrix.of_apply, Matrix.one_apply]
  by_cases e : i = j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases q && j <;> simp [sign, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one h (by decide)]
  · rw [ite_eq_right e, ite_eq_right (by cases p <;> simpa using Ne.symm e), star_zero, zero_mul]

lemma pauli_finite : pauli.Finite := by
  refine (finite_iUnion fun p => finite_iUnion fun q =>
    (Polynomial.nthRootsFinset 4 1).finite_toSet.image (tip p q)).subset ?_
  rintro _ ⟨p,q,u,h,rfl⟩
  exact mem_iUnion₂.mpr ⟨p,q,u,(Polynomial.mem_nthRootsFinset (by decide) _).mpr h,rfl⟩

lemma sign_fourth (p) : (sign p : ℂ)^4 = 1 := by cases p <;> norm_num [sign]

variable {A B : Mat Bool}

lemma pauli_one : 1 ∈ pauli := tip_one ▸ tip_mem _ _ (one_pow _)

lemma pauli_mul (ha : A ∈ pauli) (hb : B ∈ pauli) : A * B ∈ pauli := by
  obtain ⟨_,_,_,hu,rfl⟩ := pauli_iff.mp ha
  obtain ⟨_,_,_,hv,rfl⟩ := pauli_iff.mp hb
  rw [tip_mul]
  exact tip_mem _ _ (by rw [mul_pow,mul_pow,hu,hv,sign_fourth,one_mul,one_mul])

lemma pauli_fourth (h : A ∈ pauli) : A^4 = 1 :=
  let ⟨_,_,_,hu,e⟩ := pauli_iff.mp h
  e ▸ tip_fourth _ _ hu

lemma pauli_unitary (h : A ∈ pauli) : A ∈ unitary (Mat Bool) :=
  let ⟨_,_,_,hu,e⟩ := pauli_iff.mp h
  e ▸ tip_unitary _ _ hu

lemma pauli_star (h : A ∈ pauli) : Aᴴ ∈ pauli := by
  have e : A * (A * (A * A)) = 1 := by
    simpa only [pow_succ',pow_zero,mul_one] using pauli_fourth h
  rw [← Matrix.star_eq_conjTranspose,left_inv_eq_right_inv (pauli_unitary h).1 e]
  exact pauli_mul h (pauli_mul h h)

lemma pauli_comm (B : Mat Bool) (h : ∀ A ∈ pauli, A * B = B * A) :
    ∃ c : ℂ, B = c • 1 := by
  have eq (p q i j) :=
    congrArg (fun M => M i j) (h _ (tip_mem p q (one_pow _)))
  have e₁ := eq false true false true
  have e₂ := eq false true true false
  have e₃ := eq true false false true
  simp [tip,sign,Matrix.mul_apply] at e₁ e₂ e₃
  refine ⟨B false false, ?_⟩
  ext i j : 1
  cases i <;> cases j <;> simp [e₃]
  · linear_combination e₁ / 2
  · linear_combination -e₂ / 2

/-! ## Normalizers -/

def spin (A M : Mat Bool) := A * M * Aᴴ

lemma spin_mul (A B M) : spin A (spin B M) = spin (A * B) M := by
  simp only [spin, Matrix.conjTranspose_mul, mul_assoc]

lemma spin_one (M) : spin 1 M = M := by simp [spin]

lemma spin_star (h : A ∈ unitary (Mat Bool)) (M) :
    spin Aᴴ (spin A M) = M := by
  rw [spin_mul, ← Matrix.star_eq_conjTranspose,h.1,spin_one]

variable {d : ℕ}

lemma turns_one : 1 ∈ turns d := by
  simp [turns,preservesPauli]

lemma turns_mul (a : A ∈ turns d) (b : B ∈ turns d) : A * B ∈ turns d := by
  refine ⟨mul_mem a.1 b.1, ?_, by rw [Matrix.det_mul,mul_pow,a.2.2,b.2.2,one_mul]⟩
  change spin (A * B) '' pauli = pauli
  rw [show spin (A * B) = spin A ∘ spin B by ext1; exact (spin_mul ..).symm,
    image_comp, show spin B '' pauli = pauli from b.2.1]
  exact a.2.1

lemma turns_star (a : A ∈ turns d) : Aᴴ ∈ turns d := by
  refine ⟨Unitary.star_mem a.1, ?_, by rw [Matrix.det_conjTranspose, ← star_pow, a.2.2, star_one]⟩
  calc
    _ = spin Aᴴ '' (spin A '' pauli) := congrArg _ a.2.1.symm
    _ = _ := by simp [← image_comp,spin_star a.1]

lemma spin_mem (a : A ∈ turns d) (b : B ∈ pauli) : spin A B ∈ pauli :=
  Set.ext_iff.mp a.2.1 _ |>.mp ⟨_,b,rfl⟩

lemma spin_mul_right (a : A ∈ unitary (Mat Bool)) (M) :
    spin A M * A = A * M := by
  rw [spin,mul_assoc, ← Matrix.star_eq_conjTranspose, a.1,mul_one]

lemma spin_scalar (a : A ∈ turns d) (b : B ∈ turns d)
    (h : ∀ M ∈ pauli, spin A M = spin B M) :
    ∃ c : ℂ, c ^ (2*d) = 1 ∧ A = c • B := by
  have t := turns_mul (turns_star b) a
  obtain ⟨c,hc⟩ := pauli_comm (Bᴴ * A) fun M hM => by
    rw [← spin_mul_right t.1, ← spin_mul, h _ hM, spin_star b.1]
  refine ⟨c, ?_, ?_⟩
  · simpa [hc,Matrix.det_smul,pow_mul] using t.2.2
  · simpa [← mul_assoc, show B * Bᴴ = 1 from b.1.2] using congrArg (B * ·) hc

lemma turns_finite (hd : d ≠ 0) : (turns d).Finite := by
  apply Set.Finite.of_finite_fibers (fun A (M : pauli) => spin A M)
  · have := pauli_finite.to_subtype
    refine (Set.Finite.pi' fun _ => pauli_finite).subset ?_
    rintro _ ⟨A,a,rfl⟩ M
    exact spin_mem a M.2
  · rintro _ ⟨B,b,rfl⟩
    refine ((Polynomial.nthRootsFinset (2*d) (1:ℂ)).finite_toSet.image (· • B)).subset ?_
    rintro A ⟨a,h⟩
    obtain ⟨c,hc,rfl⟩ := spin_scalar a b fun M m => congrFun h ⟨M,m⟩
    exact ⟨c,(Polynomial.mem_nthRootsFinset (by positivity) _).mpr hc,rfl⟩

lemma preservesPauli_of_mem (a : A ∈ unitary (Mat Bool))
    (h : ∀ M ∈ pauli, spin A M ∈ pauli) : preservesPauli A :=
  eq_of_subset_of_ncard_le (image_subset_iff.mpr h)
    (Function.LeftInverse.injective (spin_star a)).injOn.ncard_image.ge pauli_finite

lemma preservesPauli_of (a : A ∈ unitary (Mat Bool))
    (h : ∀ M ∈ pauli, ∃ N ∈ pauli, A * M = N * A) : preservesPauli A := by
  refine preservesPauli_of_mem a fun M m => ?_
  obtain ⟨N,n,hN⟩ := h M m
  rwa [spin,hN,mul_assoc, ← Matrix.star_eq_conjTranspose,a.2,mul_one]

lemma turns_phase (hd : d ≠ 0) {u : ℂ} (h : u^d = 1) : u • (1 : Mat Bool) ∈ turns d := by
  have unit : u • (1 : Mat Bool) ∈ unitary (Mat Bool) :=
    Matrix.mem_unitaryGroup_iff'.mpr (by
      simp [star_smul,smul_smul,mul_comm u,Complex.conj_mul',
        Complex.norm_eq_one_of_pow_eq_one h hd])
  refine ⟨unit, preservesPauli_of unit (fun M m => ⟨M,m,by simp⟩), ?_⟩
  rw [Matrix.det_smul, Matrix.det_one,mul_one,pow_right_comm,h,one_pow]

lemma turns_smul (hd : d ≠ 0) {u : ℂ} (hu : u^d = 1) (a : A ∈ turns d) :
    u • A ∈ turns d := by
  simpa using turns_mul (turns_phase hd hu) a

/-! ## Basic actions -/

lemma turns_of_pow {k : ℕ} (hk : k ∣ d)
    (ha : A ∈ unitary (Mat Bool)) (hp : preservesPauli A) (h : A^k = 1) :
    A ∈ turns d :=
  ⟨ha,hp, by
    obtain ⟨_,rfl⟩ := hk
    rw [pow_mul, ← Matrix.det_pow,h,Matrix.det_one,one_pow]⟩

lemma turns_pauli (hd : 4 ∣ d) : pauli ⊆ turns d :=
  fun _ m => turns_of_pow hd (pauli_unitary m)
    (preservesPauli_of_mem (pauli_unitary m) fun _ b =>
      pauli_mul (pauli_mul m b) (pauli_star m)) (pauli_fourth m)

lemma chirp_unitary : quarterPhase ∈ unitary (Mat Bool) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j : 1
  cases i <;> cases j <;> simp [quarterPhase, Matrix.star_apply]

lemma chirp_tip (p q u) :
    quarterPhase * tip p q u = tip p (p ^^ q) (u * if p then I else 1) * quarterPhase := by
  ext i j : 1
  simp only [quarterPhase,Matrix.diagonal_mul,Matrix.mul_diagonal,tip,Matrix.of_apply]
  by_cases h : i = (p ^^ j)
  · subst i
    cases p <;> cases q <;> cases j <;> simp [sign,mul_assoc,mul_comm I u]
  · simp only [ite_eq_right h,mul_zero,zero_mul]

lemma turns_chirp (hd : 4 ∣ d) : quarterPhase ∈ turns d := by
  refine turns_of_pow hd chirp_unitary (preservesPauli_of chirp_unitary ?_) ?_
  · intro M h
    obtain ⟨p,q,u,hu,rfl⟩ := pauli_iff.mp h
    exact ⟨_,tip_mem _ _ (by cases p <;> simp [mul_pow,hu,Complex.I_pow_four]), chirp_tip ..⟩
  · rw [quarterPhase,Matrix.diagonal_pow]
    ext i j : 1
    cases i <;> cases j <;> simp [Complex.I_pow_four]

lemma binary_star : star binary = binary := by
  ext i j : 1
  simp [binary, Bool.and_comm]

lemma binary_mul : binary * binary = 1 := by
  have h : ((Real.sqrt 2 : ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  ext i j : 1
  cases i <;> cases j <;> simp [binary,sign, Matrix.mul_apply, ← pow_two,h,neg_div]
  norm_num

lemma binary_unitary : binary ∈ unitary (Mat Bool) :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [binary_star,binary_mul])

lemma binary_tip (p q u) :
    binary * tip p q u = tip q p (u * sign (p && q)) * binary := by
  ext i j : 1
  rw [mul_tip]
  cases p <;> cases q <;> cases i <;> cases j <;>
    simp [binary,tip,Matrix.mul_apply,sign,neg_div,mul_comm u]

lemma turns_binary (hd : 4 ∣ d) : binary ∈ turns d := by
  refine turns_of_pow (k := 2) ((by decide : 2 ∣ 4).trans hd) binary_unitary
    (preservesPauli_of binary_unitary ?_) (by rw [pow_two,binary_mul])
  intro M h
  obtain ⟨p,q,u,hu,rfl⟩ := pauli_iff.mp h
  exact ⟨_,tip_mem _ _ (by rw [mul_pow,hu,sign_fourth,one_mul]),binary_tip ..⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
