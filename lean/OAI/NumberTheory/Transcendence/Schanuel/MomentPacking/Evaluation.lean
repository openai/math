module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Integer samples for polynomial moments

Clearing a common denominator gives a polynomial formula for the inclusion of the moments of
an arithmetic plane. Integer sample points give an invertible evaluation matrix over ℚ at
every nonzero integer scale. The inclusion intertwines affine transport on the two moment
spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open PolyAction Matrix MovingFlags

variable {A J R S : Type*}

section

variable [CommSemiring R] [CommSemiring S] [Fintype J] (d : ℕ)

/-- Specializes at W=pQ to p^d times the inclusion along Q of the degree ≤ d moment
space. Cleared even if p not a unit, and functorial over base change. -/
def momentMap (p : R) (W : Matrix A J R) : Matrix (Mon A d) (Mon J d) R :=
  of fun m n => p^(d - m.val.degree) * affMat d W 0 m n

lemma map_momentMap (p : R) (W : Matrix A J R) (f : R →+* S) :
    (momentMap d p W).map f = momentMap d (f p) (W.map f) := by
  ext m n
  simp only [momentMap, of_apply, map_apply, map_mul, map_pow]
  rw [← map_affMat_linear d W, map_apply]

lemma momentMap_degree (p : R) (W : Matrix A J R) {m : Mon A d} {n : Mon J d}
    (h : momentMap d p W m n ≠ 0) : m.val.degree = n.val.degree :=
  (degree_eq_of_affMat (right_ne_zero_of_mul h)).symm

lemma momentMap_eq [Fintype A] (p : R) (Q : Matrix A J R) :
    momentMap d p (p • Q) = p^d • affMat d Q 0 := by
  classical
  have w : p • Q = diagonal (fun _ => p) * Q := by
    ext; rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  ext m n
  have e : evalVec d (fun _ : A => p) m = p^m.val.degree := by
    simp [evalVec, Finsupp.degree_apply, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rw [momentMap, w, of_apply, affMat_mul_linear, affMat_diagonal, diagonal_mul, e, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.le]

lemma momentMap_intertwine [Fintype A] [DecidableEq A] [DecidableEq J]
    (p : R) (W : Matrix A J R)
    (χ : R) (b : A → R) (c : J → R) (hb : W *ᵥ c = p • b)
    {F : Type*} [Field F] (i : R →+* F) (hi : Function.Injective i) (hp : p ≠ 0) :
    affMat d (χ • 1) b * momentMap d p W = momentMap d p W * affMat d (χ • 1) c := by
  have hpi : i p ≠ 0 := fun h => hp (hi (h.trans (map_zero i).symm))
  let Q := (i p)⁻¹ • W.map i
  have hW : W.map i = i p • Q := (smul_inv_smul₀ hpi _).symm
  have hQ : Q *ᵥ (i ∘ c) = i ∘ b := by
    unfold Q
    rw [smul_mulVec]
    funext a
    rw [Pi.smul_apply, ← i.map_mulVec, hb, Pi.smul_apply, smul_eq_mul p, map_mul]
    exact inv_mul_cancel_left₀ hpi _
  apply Matrix.map_injective hi
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, map_momentMap, map_affMat, map_affMat, hW, momentMap_eq,
    Matrix.map_smulₛₗ i i _ (map_mul i χ), Matrix.map_smulₛₗ i i _ (map_mul i χ),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, Matrix.smul_mul, affMat_mul, affMat_mul, Matrix.smul_mul,
    Matrix.mul_smul Q (i χ), Matrix.one_mul, Matrix.mul_one, hQ, mulVec_zero, zero_add, add_zero]

lemma momentMap_germ {ι : Type*} (u : Ultrafilter ι)
    (p : ι → R) (W : ι → Matrix A J R) :
    momentMap d (seqGerm u p) (matrixGerm u W) = matrixGerm u (fun i => momentMap d (p i) (W i)) := by
  let W' := of fun m n i => W i m n
  refine (map_momentMap d p W' (Filter.Germ.coeRingHom u.toFilter)).symm.trans ?_
  ext m n
  apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact congrArg (fun M => M m n) (map_momentMap d p W' (Pi.evalRingHom (fun _ => R) i))

end

lemma momentMap_sub {ι : Type*} [Fintype J] [SeminormedCommRing R]
    (d : ℕ) {u : Ultrafilter ι} {r : LogScale u} {p : UltraGerm u R} {W : Matrix A J (UltraGerm u R)}
    (hp : r.Sub p) (hW : r.All .sub W) :
    r.All .sub (momentMap d p W) := by
  let U : Subring (UltraGerm u R) := r.subRing
  let W' : Matrix A J U := of fun i j => ⟨W i j, hW i j⟩
  intro m n
  change momentMap d (U.subtype ⟨p, hp⟩) (W'.map U.subtype) m n ∈ U
  rw [← map_momentMap]
  exact (momentMap d (⟨p,hp⟩ : U) W' m n).property

section Sampling

variable (J) [Finite J] (d : ℕ)

lemma exists_sample_basis : ∃ u : Mon J d → J → ℤ, LinearIndependent ℚ
    (fun i => evalVec d (fun j => (u i j : ℚ))) := by
  let S := {x : J → ℚ | ∀ j, ∃ z : ℤ, (z : ℚ) = x j}
  have span : Submodule.span ℚ (evalVec d '' S) = ⊤ := by
    obtain ⟨grid, hgrid⟩ := Infinite.exists_subset_card_eq ℤ (d+1)
    refine span_evalVec_grid S (fun _ => grid.image Int.cast) 1 one_ne_zero ?_ ?_
    · intro i
      rw [Finset.card_image_of_injective _ Int.cast_injective, hgrid]
      simp
    · intro x h _ j
      obtain ⟨z, -, hz⟩ := Finset.mem_image.mp (h j)
      exact ⟨z, hz⟩
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec span
  change ∀ i j, ∃ z : ℤ, (z : ℚ) = x i j at hx
  choose u hu using hx
  exact ⟨u, by simpa only [hu, ← hb] using b.linearIndependent⟩

/-- Packet shifts yielding a basis after taking moments in arbitrarily rescaled coordinates. -/
def samplePoints : Mon J d → J → ℤ := (exists_sample_basis J d).choose

/-- Columns from sampling at p-scaled samplePoints. -/
def sampleMatrix (p : ℤ) : Matrix (Mon J d) (Mon J d) ℤ :=
  of fun m n => evalVec d (p • samplePoints J d n) m

variable [DecidableEq J]

lemma sampleMatrix_base : (sampleMatrix J d 1).det ≠ 0 := by
  let i := Int.castRingHom ℚ
  have h : IsUnit (i.mapMatrix (sampleMatrix J d 1)) := by
    refine linearIndependent_cols_iff_isUnit.mp ?_
    have e : (i.mapMatrix (sampleMatrix J d 1)).col =
        fun n => evalVec d (fun j => (samplePoints J d n j : ℚ)) := by
      funext n m
      change i (evalVec d (1 • samplePoints J d n) m) = _
      rw [one_smul, map_evalVec]
      rfl
    rw [e]
    exact (exists_sample_basis J d).choose_spec
  have det := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  intro hz
  exact det (by rw [← i.map_det, hz, map_zero])

lemma sampleMatrix_det (p : ℤ) :
    (sampleMatrix J d p).det = p^(∑ m : Mon J d, m.val.degree) * (sampleMatrix J d 1).det := by
  have e : sampleMatrix J d p =
      diagonal (fun m : Mon J d => p^m.val.degree) * sampleMatrix J d 1 := by
    ext m n
    rw [diagonal_mul, sampleMatrix, sampleMatrix, of_apply, of_apply, one_smul, evalVec_smul]
  rw [e, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]

lemma sampleMatrix_ne {p : ℤ} (hp : p ≠ 0) : (sampleMatrix J d p).det ≠ 0 := by
  rw [sampleMatrix_det]
  exact mul_ne_zero (pow_ne_zero _ hp) (sampleMatrix_base J d)

lemma sampleMatrix_det_sub {ι : Type*} {u : Ultrafilter ι} {r : LogScale u}
    {p : ι → ℤ} (hp : r.Sub (seqGerm u p)) :
    r.Sub (seqGerm u (fun i => (sampleMatrix J d (p i)).det)) := by
  simp_rw [sampleMatrix_det J d (p _)]
  let D := ∑ m : Mon J d, m.val.degree
  have he : seqGerm u (fun i => p i ^ D) = seqGerm u p ^ D := by
    exact map_pow (Filter.Germ.coeRingHom _) p D
  have h : r.Sub (seqGerm u (fun i => p i ^ D)) := by
    rw [he]
    exact Subring.pow_mem r.subRing (x := seqGerm u p) hp _
  exact h.mul (r.sub_const (sampleMatrix J d 1).det)

end Sampling

variable [CommRing R] (d : ℕ)

/-- Evaluation as a map from the one-coordinate wire. -/
def evalColumn (x : A → R) : Matrix (Mon A d) Unit R := of fun m _ => evalVec d x m

lemma map_evalColumn [CommRing S] (x : A → R) (f : R →+* S) :
    (evalColumn d x).map f = evalColumn d (f ∘ x) :=
  Matrix.ext fun m _ => map_evalVec f x m

variable [Fintype A] [DecidableEq A]

/-- Moment transport with optional scalar twist. -/
def momentTransport (χ s : Rˣ) (b : A → R) : GL (Mon A d) R :=
  s • AGL.sym d ⟨χ • 1, b⟩

lemma momentTransport_val (χ s : Rˣ) (b : A → R) :
    (momentTransport d χ s b).val = (s:R) • affMat d ((χ:R) • 1) b := rfl

lemma momentTransport_evalColumn (χ s : Rˣ) (b : A → R) :
    (momentTransport d χ s b).val * evalColumn d (χ⁻¹ • -b) =
      evalColumn d 0 * (s • (1 : GL Unit R)).val := by
  rw [momentTransport_val, Matrix.smul_mul, show (s • (1 : GL Unit R)).val = (s:R) • 1 from rfl,
    Matrix.mul_smul, Matrix.mul_one]
  congr 1
  ext m i
  change (affMat _ _ _ *ᵥ evalVec d _) m = evalVec d 0 m
  rw [affMat_mulVec_evalVec, smul_mulVec, one_mulVec, Units.smul_def, smul_smul,
    Units.mul_inv, one_smul, neg_add_cancel]

lemma momentTransport_momentMap [Fintype J] [DecidableEq J]
    (p : R) (W : Matrix A J R)
    (χ s : Rˣ) (b : A → R) (c : J → R) (hb : W *ᵥ c = p • b)
    {F : Type*} [Field F] (i : R →+* F) (hi : Function.Injective i) (hp : p ≠ 0) :
    (momentTransport d χ s b).val * momentMap d p W = momentMap d p W * (momentTransport d χ s c).val := by
  rw [momentTransport_val, momentTransport_val, Matrix.smul_mul, Matrix.mul_smul,
    momentMap_intertwine d p W (χ:R) b c hb i hi hp]

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking
