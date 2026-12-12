module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameFrob
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameDigit

/-!
# Interpolation of the first cocharacter from inertia digits

We interpolate from a finite-order matrix diagonalized with eigenvalues
assigned a given list of digits. Diagonalizing in that basis and using
the digits as weights gives a cocharacter; bounded-degree identities
on matrix powers transfer to identities on the cocharacter.
If the matrix is Frobenius-fixed, we show that the Frobenius conjugates
of the cocharacter commute and recover the matrix by a product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix

variable {n k : Type*} [DecidableEq n] [Fintype n] [Field k]

def diagonalGL : (n → kˣ) →* GL n k :=
  let v : (n → kˣ) →* (n → k) :=
    { toFun x i := (x i).val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  ((diagonalRingHom n k).toMonoidHom.comp v).toHomUnits

theorem diagonalGL_val (x : n → kˣ) :
    (diagonalGL x).val = diagonal (fun i => (x i).val) := rfl

def torus (B : GL n k) : (n → kˣ) →* GL n k :=
  (MulAut.conj B).toMonoidHom.comp diagonalGL

theorem torus_apply (B : GL n k) (x : n → kˣ) :
    torus B x = B * diagonalGL x * B⁻¹ := rfl

theorem hom_torus (ν : Cochar n k) (t : kˣ) :
    ν.hom t = torus ν.2 (fun i => t ^ ν.1 i) := Units.ext rfl

theorem torus_eq (B C : GL n k) (x y : n → kˣ) :
    torus B x = torus C y ↔ ∀ i j, (B⁻¹ * C).val i j ≠ 0 → x i = y j := by
  rw [torus_apply, torus_apply, ← mul_left_inj C, ← mul_right_inj B⁻¹]
  simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  rw [mul_assoc (diagonalGL _), Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Units.val_mul, diagonalGL_val, diagonal_mul, mul_diagonal]
  rw [mul_comm, mul_eq_mul_left_iff, ← Units.ext_iff]
  tauto

theorem map_torus {L : Type*} [Field L] (f : k →+* L) (B : GL n k) (x : n → kˣ) :
    GeneralLinearGroup.map f (torus B x) =
      torus (GeneralLinearGroup.map f B) (fun i => Units.map f.toMonoidHom (x i)) := by
  rw [torus_apply, torus_apply, map_mul, map_mul, map_inv]
  congr 2
  ext i j
  change f ((diagonalGL x).val i j) = _
  rw [diagonalGL_val, diagonalGL_val, diagonal_apply, diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero f

/-- The matrix `T` with prescribed one-digit interpolation `ν`. -/
def Interpolates (p m : ℕ) (ζ : kˣ) (D : ℕ) (T : GL n k) (ν : Cochar n k) : Prop :=
  ∃ x, T = torus ν.2 x ∧ ∀ i, Digit p m ζ D (x i) (ν.1 i)

/-- Some interpolation with the given weights. -/
def Matches (p m : ℕ) (ζ : kˣ) (D : ℕ) (T : GL n k) (w : n → ℤ) : Prop :=
  ∃ B, Interpolates p m ζ D T (w, B)

variable {p m : ℕ} {ζ : kˣ} {D : ℕ} {T : GL n k} {ν : Cochar n k}

theorem Interpolates.mono {E} (h : Interpolates p m ζ D T ν) (hle : D ≤ E) :
    Interpolates p m ζ E T ν := by
  obtain ⟨x, e, d⟩ := h
  exact ⟨x, e, fun i => (d i).mono hle⟩

theorem Matches.mono {E w} (h : Matches p m ζ D T w) (hle : D ≤ E) :
    Matches p m ζ E T w :=
  let ⟨B, hB⟩ := h
  ⟨B, hB.mono hle⟩

theorem Interpolates.joined (h : Interpolates p m ζ D T ν) (t : kˣ) (i j : n) :
    Joined p m ζ t D (fun a => (T ^ a).val i j) ((ν.hom t).val i j) := by
  obtain ⟨x, rfl, d⟩ := h
  rw [hom_torus]
  simp_rw [← map_pow]
  simp only [torus_apply, Units.val_mul, diagonalGL_val]

  simp only [Matrix.mul_apply (N := (ν.2⁻¹).val), mul_diagonal]
  apply Joined.sum
  intro l _
  exact ((d l).joined.mul_left _).mul_right _

theorem Interpolates.joined_inv (h : Interpolates p m ζ D T ν) (t : kˣ) (i j : n) :
    Joined p m ζ t D (fun a => ((T ^ a)⁻¹).val i j) (((ν.hom t)⁻¹).val i j) := by
  let ν' : Cochar n k := (-ν.1, ν.2)
  have h' : Interpolates p m ζ D T⁻¹ ν' := by
    obtain ⟨x, rfl, d⟩ := h
    exact ⟨x⁻¹, (map_inv _ _).symm, fun i => (d i).inv⟩
  have eq : (ν.hom t)⁻¹ = ν'.hom t := by
    rw [hom_torus, hom_torus, ← map_inv]
    congr 1
    ext i
    simp [ν']
  simp only [eq, ← inv_pow]
  exact h'.joined t i j

section
variable [Fact p.Prime] [CharP k p]

private lemma nz (C : GL n k) (i : n) : ∃ j, C.val i j ≠ 0 := by
  by_contra! h
  have e := congrArg (fun M : Matrix n n k => M i i) C.val_inv
  simp [Matrix.mul_apply, h] at e

private lemma fixed_iter (h : GeneralLinearGroup.map (frobenius k p) T = T) (a : ℕ) :
    GeneralLinearGroup.map (iterateFrobenius k p a) T = T := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one, GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply, h, ih]

omit [Fact p.Prime] [CharP k p] in
private lemma p_inj (ok : RangeOK p m ζ D) (a : ℕ) :
    Function.Injective (fun x : kˣ => x ^ (p ^ a)) := by
  induction a with
  | zero => simpa using! (Function.injective_id (α := kˣ))
  | succ a ih =>
    simp only [pow_succ, pow_mul]
    exact ok.injective.comp ih

/-- Transport one Frobenius cocharacter back to the same basis. Its weight at `i`
is determined by a digit at the corresponding root of the original eigenvalue. -/
private lemma transport (x : n → kˣ) (ok : RangeOK p m ζ D)
    (d : ∀ i, Digit p m ζ D (x i) (ν.1 i))
    (fixed : GeneralLinearGroup.map (frobenius k p) (torus ν.2 x) = torus ν.2 x)
    (a : ℕ) :
    ∃ (y : n → kˣ) (h : n → ℤ), (∀ i, y i ^ (p ^ a) = x i) ∧
      (∀ i, Digit p m ζ D (y i) (h i)) ∧
      (∀ t, (ν.fr p a).hom t = torus ν.2 (fun i => t ^ h i)) := by
  let C := (ν.fr p a).2
  have e : torus ν.2 x = torus C (fun j => (x j) ^ (p ^ a)) := by
    exact (fixed_iter fixed a).symm.trans (map_torus _ _ _)
  have rel := (torus_eq ..).mp e
  choose j hj using nz (ν.2⁻¹ * C)
  have eq (i) : x (j i) ^ p ^ a = x i := (rel i _ (hj i)).symm
  refine ⟨fun i => x (j i), fun i => ν.1 (j i), eq, fun i => d (j i), fun t => ?_⟩
  rw [hom_torus]
  refine Eq.symm ((torus_eq ..).mpr fun i l hil => ?_)
  have e' : x (j i) = x l := p_inj ok a ((eq i).trans (rel i l hil))
  have : ν.1 (j i) = ν.1 l := (d (j i)).unique (by rw [e']; exact d l) ok
  simp only [this]
  rfl

theorem Interpolates.reconstruct {b : ℕ}
    (hi : Interpolates p m ζ D T ν)
    (ok : RangeOK p m ζ D)
    (fixed : GeneralLinearGroup.map (frobenius k p) T = T)
    (hm : p ^ b = m + 1) :
    ν.FrCommute p ∧
      (ν.fr p b).hom = ν.hom ∧
      ν.frProd p b ζ = T := by
  obtain ⟨x, rfl, d⟩ := hi
  choose y h eq dig act using transport x ok d fixed
  have y0 (i) : y 0 i = x i := by simpa using eq 0 i
  have step (a i) : y (a + 1) i ^ p = y a i := by
    apply p_inj ok a
    simp only [← pow_mul, ← pow_succ', eq]
  have wrap (i) : y b i = x i := by
    apply p_inj ok b
    beta_reduce
    rw [eq, hm, pow_succ, (d i).pow_eq_one ok.primitive, one_mul]
  refine ⟨fun a a' t t' => ?_, MonoidHom.ext (fun t => ?_), ?_⟩
  · rw [act, act]
    exact (Commute.all ..).map _
  · have e (i) : h b i = ν.1 i :=
      (dig b i).unique (by rw [wrap]; exact d i) ok
    rw [act, hom_torus]
    simp_rw [e]
  have prod (l) : ν.frProd p l ζ = torus ν.2
      (fun i => ∏ a ∈ Finset.range l, (ζ ^ p ^ a) ^ h a i) := by
    induction l with
    | zero =>
      simp only [Cochar.frProd_zero, Finset.range_zero, Finset.prod_empty]
      exact (map_one _).symm
    | succ l ih =>
      rw [Cochar.frProd_succ, ih, act, ← map_mul]
      simp_rw [Finset.prod_range_succ]
      rfl
  rw [prod]
  congr 1
  funext i
  exact (ok.reconstruct (x := fun a => y a i) (h := fun a => h a i) hm
    (step · i) ((wrap i).trans (y0 i).symm) (dig · i)).trans (y0 i)

end

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
