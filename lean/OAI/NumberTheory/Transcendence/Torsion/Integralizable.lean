module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Torsion.Realize
import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Integralizability and subquotients

If one operator family comes from an adelic representation in a
rational frame (`Integralizable`), so does any subquotient, with
some choice of rational frame.

Main tool: `rectify_injective`. An injective matrix over ℚ
can be made integral and even split over ℤ by a rational change
of basis on the source. This lets us compress adelic representations
by integral matrices.

Also: tensor constructions; lines.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups Function

/-! ## Rectification lemma -/

section rectangle
variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

theorem rectify_injective (A : Matrix m n ℚ) (h : Injective A.mulVec) :
    ∃ (b : GL n ℚ) (i : Matrix m n ℤ) (p : Matrix n m ℤ),
    A * b.val = i.map (Int.castRingHom ℚ) ∧ p * i = 1 := by
  obtain ⟨W, hW⟩ := Summand.exists_over A.mulVecLin.range
  have hc : Fintype.card n = Fintype.card W.s := by
    have hr := LinearMap.finrank_range_of_inj (f := A.mulVecLin) h
    rw [← hW, Summand.finrank_over, Module.finrank_fintype_fun_eq_card] at hr
    simpa using hr.symm
  let e := Fintype.equivOfCardEq hc
  let i := W.incl.submatrix id e
  let p := W.coord.submatrix e id
  have hp : p * i = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ bijective_id, W.coord_incl]
    ext; simp [Matrix.one_apply]
  have hi (j) : (i.map (Int.castRingHom ℚ)).col j ∈ A.mulVecLin.range := by
    rw [← hW]
    exact W.col_mem_over (e j)
  choose x hx using fun j => LinearMap.mem_range.mp (hi j)
  let b := Matrix.of fun k j => x j k
  have hb : A * b = i.map (Int.castRingHom ℚ) :=
    Matrix.ext fun k j => congrFun (hx j) k
  have hb' : IsUnit b := by
    refine isUnit_iff_exists_inv'.mpr ⟨p.map (Int.castRingHom ℚ) * A, ?_⟩
    rw [Matrix.mul_assoc, hb, ← Matrix.map_mul, hp, Matrix.map_one] <;> simp
  exact ⟨hb'.unit, i, p, hb, hp⟩

end rectangle

lemma matrix_map_map_int {m n R S : Type*} [NonAssocRing R] [NonAssocRing S]
    (i : Matrix m n ℤ) (f : R →+* S) :
    (i.map (Int.castRingHom R)).map f = i.map (Int.castRingHom S) :=
  Matrix.ext fun _ _ => map_intCast f _

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

local notation "Q" => algebraMap ℚ ℂ
local notation "C" => GeneralLinearGroup.map Q
local notation "I" => Int.castRingHom ℂ
local notation "H" => Int.castRingHom ZHat

theorem rectify_injective_complex (A : Matrix m n ℂ)
    (hr : IsRationalPoint ℚ A) (h : Injective A.mulVec) :
    ∃ (b : GL n ℚ) (i : Matrix m n ℤ) (p : Matrix n m ℤ),
    A * (C b).val = i.map I ∧ p * i = 1 := by
  obtain ⟨A, rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
  have hi : Injective A.mulVec := by
    intro x y hxy
    have eq : Q ∘ x = Q ∘ y := by
      apply h
      funext i
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hxy]
    exact funext fun i => (Q).injective (congrFun eq i)
  obtain ⟨b, i, p, hb, hp⟩ := rectify_injective A hi
  refine ⟨b, i, p, ?_, hp⟩
  change A.map Q * b.val.map Q = _
  rw [← Matrix.map_mul, hb, matrix_map_map_int]

/-! ## Subrepresentations -/

namespace Integralizable

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {T : Nat.Primes × G → GL n ℂ} {U : Nat.Primes × G → GL m ℂ}

private lemma realizes_of_split
    (ρ : G →* GL m ZHat) (hc : Continuous ρ)
    (i : Matrix m n ℤ) (p : Matrix n m ℤ) (hp : p * i = 1)
    (hi : ∀ l g, i.map I * (T (l,g)).val = (realize ρ l g).val * i.map I) :
    ∃ σ : G →* GL n ZHat, Continuous σ ∧ ∀ l g, T (l,g) = realize σ l g := by
  have hp' : p.map I * i.map I = 1 := by
    rw [← Matrix.map_mul, hp, Matrix.map_one] <;> simp
  have cancel {x y : Matrix n n ℂ} (h : i.map I * x = i.map I * y) : x = y := by
    simpa only [← Matrix.mul_assoc, hp', Matrix.one_mul] using congrArg (p.map I * ·) h
  apply exists_realize_of_matrix T _ (fun g => p.map H * (ρ g).val * i.map H)
  · exact (continuous_const.matrix_mul (Units.continuous_val.comp hc)).matrix_mul continuous_const
  · intro l g
    rw [Matrix.map_mul, Matrix.map_mul, matrix_map_map_int, matrix_map_map_int,
      ← realize_val, Matrix.mul_assoc, ← hi, ← Matrix.mul_assoc, hp', Matrix.one_mul]
  · intro l g k
    apply Units.ext
    apply cancel
    rw [hi, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← hi,
      ← Matrix.mul_assoc, ← hi, Matrix.mul_assoc]

private lemma of_injective_realize
    (ρ : G →* GL m ZHat) (hc : Continuous ρ)
    (A : Matrix m n ℂ) (hr : IsRationalPoint ℚ A) (hA : Injective A.mulVec)
    (hcomm : ∀ l g, A * (T (l,g)).val = (realize ρ l g).val * A) :
    Integralizable T := by
  obtain ⟨b, i, p, hb, hp⟩ := rectify_injective_complex A hr hA
  let V := fun x => (C b)⁻¹ * T x * C b
  have hV l g : i.map I * (V (l,g)).val = (realize ρ l g).val * i.map I := by
    dsimp only [V]
    rw [← hb, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C b).val, Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  obtain ⟨σ, hc, hσ⟩ := realizes_of_split ρ hc i p hp hV
  exact ⟨σ, b, hc, fun l g => by rw [← hσ]; simp [V, mul_assoc]⟩

theorem of_injective (h : Integralizable U)
    (A : Matrix m n ℂ) (hr : IsRationalPoint ℚ A) (hA : Injective A.mulVec)
    (hcomm : ∀ x, A * (T x).val = (U x).val * A) :
    Integralizable T := by
  obtain ⟨ρ, b, hc, hρ⟩ := h
  apply of_injective_realize ρ hc ((C b)⁻¹.val * A)
  · have hb : IsRationalPoint ℚ (C b) := isRationalPoint_gl_iff_range.mpr ⟨_, rfl⟩
    intro σ hσ
    rw [twist_matrix_mul, hr σ hσ, (isRationalPoint_gl_iff.mp hb.inv) σ hσ]
  · intro x y hxy
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
    exact hA (Matrix.mulVec_injective_of_isUnit (Units.isUnit _) hxy)
  · intro l g
    rw [Matrix.mul_assoc, hcomm, hρ, Units.val_mul, Units.val_mul]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-! ## Quotients and tensor operations -/

lemma dual (h : Integralizable T) :
    Integralizable (fun x => glDual (T x)) := by
  obtain ⟨ρ, b, hc, ht⟩ := h
  refine ⟨glDual.comp ρ, glDual b, continuous_glDual.comp hc, fun l g => ?_⟩
  beta_reduce
  rw [ht, map_mul, map_mul, map_inv, realize_apply, realize_apply,
    MonoidHom.comp_apply, map_glDual, map_glDual]

lemma dual_iff : Integralizable (fun x => glDual (T x)) ↔ Integralizable T :=
  ⟨fun h => h.dual, dual⟩

theorem of_surjective (h : Integralizable U)
    (A : Matrix n m ℂ) (hr : IsRationalPoint ℚ A) (hA : Surjective A.mulVec)
    (hcomm : ∀ x, A * (U x).val = (T x).val * A) :
    Integralizable T := by
  rw [← dual_iff]
  apply h.dual.of_injective Aᵀ
  · exact isRationalPoint_matrix_iff.mpr fun i j =>
      isRationalPoint_matrix_iff.mp hr j i
  · obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
    exact LeftInverse.injective (g := Bᵀ.mulVec) fun x => by
      rw [mulVec_mulVec, ← transpose_mul, hB, transpose_one, one_mulVec]
  · intro x
    rw [glDual_val, glDual_val, ← transpose_mul, ← transpose_mul]
    apply congrArg transpose
    calc
      _ = ((T x)⁻¹).val * (A * (U x).val) * ((U x)⁻¹).val := by
        simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [hcomm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma trivial : Integralizable (fun _ : Nat.Primes × G => (1 : GL n ℂ)) :=
  of_realize 1 continuous_const fun _ _ => by simp [realize_apply]

lemma sum (hT : Integralizable T) (hU : Integralizable U) :
    Integralizable (fun x => glSum (T x, U x)) := by
  obtain ⟨ρ, a, hc, ht⟩ := hT
  obtain ⟨σ, b, hd, hu⟩ := hU
  refine ⟨glSum.comp (ρ.prod σ), glSum (a,b), continuous_glSum.comp (hc.prodMk hd),
    fun l g => ?_⟩
  simp only [ht, hu, realize_apply, MonoidHom.comp_apply, MonoidHom.prod_apply, map_glSum]
  rw [← map_inv glSum, ← map_mul, ← map_mul]
  rfl

lemma tens (hT : Integralizable T) (hU : Integralizable U) :
    Integralizable (fun x => glTens (T x, U x)) := by
  obtain ⟨ρ, a, hc, ht⟩ := hT
  obtain ⟨σ, b, hd, hu⟩ := hU
  refine ⟨glTens.comp (ρ.prod σ), glTens (a,b), continuous_glTens.comp (hc.prodMk hd),
    fun l g => ?_⟩
  simp only [ht, hu, realize_apply, MonoidHom.comp_apply, MonoidHom.prod_apply, map_glTens]
  rw [← map_inv glTens, ← map_mul, ← map_mul]
  rfl

lemma reindex (h : Integralizable T) (e : n ≃ m) :
    Integralizable (fun x => glReindex e (T x)) := by
  obtain ⟨ρ, b, hc, ht⟩ := h
  refine ⟨(glReindex e).toMonoidHom.comp ρ, glReindex e b, (continuous_glReindex e).comp hc,
    fun l g => ?_⟩
  beta_reduce
  rw [ht, map_mul, map_mul, map_inv, realize_apply, realize_apply,
    MonoidHom.comp_apply, ← map_glReindex, ← map_glReindex]
  rfl

lemma changeFrame (h : Integralizable T) (b : GL n ℚ) :
    Integralizable (fun x => C b * T x * (C b)⁻¹) := by
  obtain ⟨ρ, c, hc, ht⟩ := h
  exact ⟨ρ, b * c, hc, fun _ _ => by simp only [ht, map_mul, _root_.mul_inv_rev, mul_assoc]⟩

/-! ## Lines -/

variable {L : Nat.Primes × G → GL Unit ℂ}

lemma lineTwist (h : Integralizable T) (hL : Integralizable L) :
    Integralizable (fun x => gl1 (L x) • T x) := by
  simp only [gl1_smul_eq_reindex]
  exact (h.tens hL).reindex _

lemma exists_realize_line (hL : Integralizable L) :
    ∃ χ : G →* GL Unit ZHat, Continuous χ ∧ ∀ l g, L (l,g) = realize χ l g := by
  obtain ⟨χ, b, hc, h⟩ := hL
  exact ⟨χ, hc, fun l g => by rw [h, gl_unit_comm (C b), mul_inv_cancel_right]⟩

lemma line_unit (hL : Integralizable L) (g : G) :
    ∃ u : ZHatˣ, ∀ l, gl1 (L (l,g)) = Units.map (ZHat.std l).toMonoidHom u := by
  obtain ⟨χ, _, h⟩ := hL.exists_realize_line
  exact ⟨gl1 (χ g), fun l => by rw [h, realize_apply, gl1_map]⟩

/-! ## Application in comparison systems -/

variable {K : IntermediateField ℚ ℂ} {J : Type*}

/-- Integralizable slots descend through subquotients. -/
theorem subquotient_comp {X : RSys K J n} {Y : RSys K J m}
    (r : Nat.Primes × G → J)
    (hy : Integralizable (Y.T ∘ r)) (h : X.Subquotient Y) :
    Integralizable (X.T ∘ r) := by
  obtain ⟨k, Z, i, p, hi, hi', hp, hp'⟩ := h
  have hz : Integralizable (Z.T ∘ r) :=
    hy.of_injective i hi.rat hi' (fun _ => hi.comm _)
  exact hz.of_surjective p hp.rat hp' (fun _ => hp.comm _)

/-- Integralizability is tensor closed, for any given indexing of the slots. -/
theorem tensorClosed (r : Nat.Primes × G → J) :
    RSys.Pred.TensorClosed (K := K)
      (fun _ _ _ X => Integralizable (X.T ∘ r)) where
  unit := trivial
  sum := by intros _ _ _ _ _ _ _ _ hx hy; exact hx.sum hy
  tens := by intros _ _ _ _ _ _ _ _ hx hy; exact hx.tens hy
  dual := by intros _ _ _ _ hx; exact hx.dual
  subquotient := by intros _ _ _ _ _ _ _ _ hy h; exact hy.subquotient_comp r h

theorem subquotient {X : RSys K (Nat.Primes × G) n} {Y : RSys K (Nat.Primes × G) m}
    (hy : Integralizable Y.T) (h : X.Subquotient Y) :
    Integralizable X.T :=
  subquotient_comp id hy h

end Integralizable

end OAI.NumberTheory.Transcendence
