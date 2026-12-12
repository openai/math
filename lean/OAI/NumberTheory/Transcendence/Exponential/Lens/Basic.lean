module
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Polynomial lenses for framed comparison systems

A lens from system `Y` to system `X` extracts a frame for `X` as an equivariant rational
function of one input vector for `Y`. Concretely, it gives a matrix numerator and a
scalar denominator using polynomials; they are integral on the Betti side, over `K`
on the de Rham side. Equivariance for the extra operators and the comparison isomorphism
holds without division over the entire input space: each intertwining identity is
allowed a common nonzero scalar factor, independent of the input. And there is an
integral input (the "focus") giving the identity with nonzero denominator.

Later we use this to drive displacement coding, passing from decks for a vertex `Y` to
equivariant row identities involving a comparison system `X` extracted from it by
tensor operations and subquotients. In this file we treat the tensor operations:
sums, products, duals. For a sum or product we also sum the source systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Groups Matrix
open scoped Kronecker

variable {m n R S : Type} [CommRing R] [CommRing S]

namespace Lens

@[ext]
structure Pair (m R : Type) where
  N : Matrix m m R
  d : R

namespace Pair

@[simps]
def map (f : R →+* S) (P : Pair m R) : Pair m S := ⟨P.N.map f, f P.d⟩

@[simps]
def sum (P : Pair m R) (Q : Pair n R) : Pair (m ⊕ n) R :=
  ⟨fromBlocks (Q.d • P.N) 0 0 (P.d • Q.N), P.d * Q.d⟩

@[simps]
def tens (P : Pair m R) (Q : Pair n R) : Pair (m × n) R :=
  ⟨P.N ⊗ₖ Q.N, P.d * Q.d⟩

@[simps]
def image [Fintype m] (P : Pair m R) (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    Pair n R :=
  ⟨f * P.N * s, b * P.d⟩

@[simp]
lemma map_sum (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.sum Q).map f = (P.map f).sum (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _)
  ext (i|i) (j|j) <;> first | exact _root_.map_mul f _ _ | exact _root_.map_zero f

@[simp]
lemma map_tens (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.tens Q).map f = (P.map f).tens (Q.map f) := by
  ext <;> exact _root_.map_mul f _ _

@[simp]
lemma map_image [Fintype m] (g : R →+* S) (P : Pair m R)
    (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    (P.image f s b).map g = (P.map g).image (f.map g) (s.map g) (g b) := by
  refine Pair.ext ?_ (_root_.map_mul g _ _)
  simp only [map_N, image_N, Matrix.map_mul]

variable [DecidableEq m] [DecidableEq n]

@[simps]
def pure : Pair m R := ⟨1, 1⟩

@[simp]
lemma map_pure (f : R →+* S) :
    (pure (m := m)).map f = pure :=
  Pair.ext (Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)) (_root_.map_one f)

@[simp]
lemma sum_pure : (pure (m := m) (R := R)).sum (pure (m := n)) = pure := by
  apply Pair.ext <;> simp [fromBlocks_one]

@[simp]
lemma tens_pure : (pure (m := m) (R := R)).tens (pure (m := n)) = pure := by
  apply Pair.ext <;> simp

variable [Fintype m] [Fintype n]

@[simps]
def dual (P : Pair m R) : Pair m R :=
  ⟨P.d • P.N.adjugateᵀ, P.N.det⟩

@[simp]
lemma dual_pure : (pure (m := m) (R := R)).dual = pure := by
  apply Pair.ext <;> simp

@[simp]
lemma map_dual (f : R →+* S) (P : Pair m R) : P.dual.map f = (P.map f).dual := by
  refine Pair.ext ?_ (f.map_det _)
  simp only [map_N, dual_N, map_d]
  rw [Matrix.map_smul' _ _ _ (_root_.map_mul f)]
  exact congrArg (fun x => f P.d • xᵀ) (f.map_adjugate _)

end Pair

variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

structure Along (g : GL m R) (c : R) (P P' : Pair m R) : Prop where
  N : P'.N = c • (g.val * P.N)
  d : P'.d = c * P.d

variable {P P' : Pair m R} {Q Q' : Pair n R}
variable {g : GL m R} {h : GL n R} {c c' : R}

lemma Along.rfl : Along 1 1 P P := ⟨by simp, by simp⟩

lemma Along.comp {P'' : Pair m R} {g' : GL m R}
    (a : Along g' c' P' P'') (b : Along g c P P') :
    Along (g' * g) (c' * c) P P'' where
  N := by rw [a.N, b.N, mul_smul_comm, Units.val_mul, mul_assoc, mul_smul]
  d := by rw [a.d, b.d, mul_assoc]

lemma Along.map (a : Along g c P P') (f : R →+* S) :
    Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    rfl
  d := by rw [Pair.map_d, a.d, _root_.map_mul]; rfl

lemma Along.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f)) : Along g c P P' where
  N := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    exact a.N
  d := hf (a.d.trans (_root_.map_mul f _ _).symm)

lemma Along.sum (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glSum (g, h)) (c * c') (P.sum Q) (P'.sum Q') where
  N := by
    simp only [Pair.sum_N, a.N, b.N, a.d, b.d, glSum_val, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul, smul_zero, mul_smul_comm, smul_smul]
    rw [mul_comm (c' * _) c, ← mul_assoc, mul_right_comm c P.d]
  d := by rw [Pair.sum_d, a.d, b.d, Pair.sum_d, mul_mul_mul_comm]

lemma Along.tens (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glTens (g, h)) (c * c') (P.tens Q) (P'.tens Q') where
  N := by
    rw [Pair.tens_N, Pair.tens_N, a.N, b.N, glTens_val, ← mul_kronecker_mul,
        smul_kronecker, kronecker_smul, mul_smul]
  d := by rw [Pair.tens_d, a.d, b.d, Pair.tens_d, mul_mul_mul_comm]

lemma Along.image (a : Along g c P P') {f f' : Matrix n m R} (s : Matrix m n R) (b : R)
    (hf : f' * g.val = h.val * f) :
    Along h c (P.image f s b) (P'.image f' s b) where
  N := by
    rw [Pair.image_N, Pair.image_N, a.N, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hf, Matrix.mul_assoc h.val, Matrix.mul_assoc]
  d := by rw [Pair.image_d, Pair.image_d, a.d, mul_left_comm]

lemma Along.dual (a : Along g c P P') :
    Along (glDual g) (c • g.val).det P.dual P'.dual where
  N := by
    have : c • (c • g.val).adjugate = (c • g.val).det • (g⁻¹).val := by
      apply g.isUnit.mul_left_cancel
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    rw [Pair.dual_N, Pair.dual_N, a.d, a.N, ← Matrix.smul_mul,
      adjugate_mul_distrib, transpose_mul, mul_comm c P.d, mul_smul, ← Matrix.smul_mul,
      ← transpose_smul, this, transpose_smul, Matrix.smul_mul, smul_comm, Matrix.mul_smul]
    rfl
  d := by rw [Pair.dual_d, Pair.dual_d, a.N, ← Matrix.smul_mul, det_mul]

structure Focused (P : Pair m R) : Prop where
  N : P.N = P.d • (1 : Matrix m m R)
  d : P.d ≠ 0

omit [Fintype m] in
lemma Focused.map (a : Focused P) (f : R →+* S) (hf : f P.d ≠ 0) : Focused (P.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f),
        Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
    rfl
  d := hf

lemma focused_iff : Focused P ↔ ∃ c : R, c ≠ 0 ∧ Along 1 c .pure P := by
  constructor
  · exact fun a => ⟨_, a.d, by simpa using a.N, by simp⟩
  rintro ⟨c, hc, a⟩
  have : P.d = c := by simpa using a.d
  subst c
  exact ⟨by simpa using a.N, hc⟩

variable [NoZeroDivisors R]

lemma Focused.sum (a : Focused P) (b : Focused Q) : Focused (P.sum Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glSum ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glSum
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.sum_pure] using a.sum b⟩

lemma Focused.tens (a : Focused P) (b : Focused Q) : Focused (P.tens Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glTens ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glTens
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.tens_pure] using a.tens b⟩

omit [Fintype n] in
lemma Focused.image (a : Focused P) {f : Matrix n m R} {s : Matrix m n R} {b : R}
    (hb : b ≠ 0) (hf : f * s = b • (1 : Matrix n n R)) :
    Focused (P.image f s b) where
  N := by
    rw [Pair.image_N, Pair.image_d, a.N, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hf, smul_smul, mul_comm]
  d := mul_ne_zero hb a.d

variable [Nontrivial R]

lemma det_smul_ne_zero (g : GL m R) (hc : c ≠ 0) : (c • g.val).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

lemma Focused.dual (a : Focused P) : Focused P.dual := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  exact ⟨_, det_smul_ne_zero (1 : GL m R) hc, by simpa using a.dual⟩

end Lens

namespace Lens
open MvPolynomial

variable {u v : Type} {K : IntermediateField ℚ ℂ} {I : Type*}

def beval (x : u → R) : MvPolynomial u ℤ →+* R := eval₂Hom (Int.castRingHom _) x

def reval (K : IntermediateField ℚ ℂ) (x : u → ℂ) :
    MvPolynomial u K →+* ℂ := eval₂Hom (algebraMap K ℂ) x

lemma Pair.map_beval (P : Pair m (MvPolynomial u ℤ)) (f : R →+* S) (x : u → R) :
    (P.map (beval x)).map f = P.map (beval (f ∘ x)) := by
  change P.map (f.comp (beval x)) = _
  congr 1
  ext <;> simp [beval]

variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]

/-- Polynomial lens at one focus. -/
structure LensAt (Y : RSys K I u) (A : RSys K I m) (a : u → ℤ) where
  B : Pair m (MvPolynomial u ℤ)
  R : Pair m (MvPolynomial u K)
  focus : Focused (B.map (beval a))
  alongP : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along A.P c (B.map (beval x))
    (R.map (reval K (Y.P.val *ᵥ x)))
  alongT (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along (A.T i) c (B.map (beval x))
    (B.map (beval ((Y.T i).val *ᵥ x)))

variable {Y : RSys K I u} {A : RSys K I m} {A' : RSys K I n} {a : u → ℤ}

namespace LensAt

def unit (Y : RSys K I u) (a : u → ℤ) : LensAt Y (RSys.unit K I) a where
  B := .pure
  R := .pure
  focus := by rw [Pair.map_pure, focused_iff]; exact ⟨_, one_ne_zero, .rfl⟩
  alongP := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
  alongT _ := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩

def sum (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.sum A') a where
  B := L.B.sum L'.B
  R := L.R.sum L'.R
  focus := by rw [Pair.map_sum]; exact L.focus.sum L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩

def tens (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.tens A') a where
  B := L.B.tens L'.B
  R := L.R.tens L'.R
  focus := by rw [Pair.map_tens]; exact L.focus.tens L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩

def dual (L : LensAt Y A a) : LensAt Y A.dual a where
  B := L.B.dual
  R := L.R.dual
  focus := by rw [Pair.map_dual]; exact L.focus.dual
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero A.P hc, fun x => (h x).dual⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero (A.T i) hc, fun x => (h x).dual⟩

omit [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v] in
private lemma map_rename {T S : Type} [CommRing T] [CommRing S]
    (P : Pair m (MvPolynomial u T)) (f : u → v) (g : T →+* S) (x : v → S) :
    (P.map (rename f).toRingHom).map (eval₂Hom g x) =
      P.map (eval₂Hom g (x ∘ f)) := by
  change P.map ((eval₂Hom g x).comp (rename f).toRingHom) = _
  congr 1
  ext <;> simp

def enlarge (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) (f : u → v)
    (ha : b ∘ f = a)
    (hP : ∀ x, (Z.P.val *ᵥ x) ∘ f = Y.P.val *ᵥ (x ∘ f))
    (hT : ∀ i x, ((Z.T i).val *ᵥ x) ∘ f = (Y.T i).val *ᵥ (x ∘ f)) :
    LensAt Z A b where
  B := L.B.map (rename f).toRingHom
  R := L.R.map (rename f).toRingHom
  focus := by rw [beval, map_rename, ha]; exact L.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [beval, reval, map_rename, hP]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [beval, map_rename, hT]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩

private lemma glSum_mulVec (g : GL u ℂ) (h : GL v ℂ) (x : u ⊕ v → ℂ) :
    (glSum (g, h)).val *ᵥ x =
      Sum.elim (g.val *ᵥ (x ∘ Sum.inl)) (h.val *ᵥ (x ∘ Sum.inr)) := by
  rw [glSum_val, ← fromBlocks_mulVec_sumElim_diag]
  congr 1
  funext i
  cases i <;> rfl

def inl (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Y.sum Z) A (Sum.elim a b) :=
  enlarge L _ _ Sum.inl rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)

def inr (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Z.sum Y) A (Sum.elim b a) :=
  enlarge L _ _ Sum.inr rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)

end LensAt

end Lens

end OAI.NumberTheory.Transcendence.Exponential
