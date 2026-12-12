module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Arcs — a shared path packet for the continuation constructions

This file defines `Available`, a key lemma target used both in the proof
of the drive (arithmetic path shifts) and for sharp approximation
(loop gates). It concerns transport along **one path** and makes no
reference to the applications. As in the analytic continuation lemma,
parameters can grow simultaneously and polynomial savings are explicit;
the fixed constants need not be effective.

* `Transition`: top level data, like the path transfer and the menu
  of all monodromy-translated path transfers at each embedding.
* `Realization`: scalar arithmetic Cauchy matrix, with the analytic
  continuation conclusion after coupling to any polynomial register
  using two endpoint series.
* `Available`: existence with costs; see end of file.

All matrices act on columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm

/-! ## Auxiliary lifts into a triple tensor product -/

section Tensor

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}

def onLast (H : Type*) [DecidableEq H] (M : Matrix (J × K) (J' × K') R) :
    Matrix ((H × J) × K) ((H × J') × K') R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm
    ((1 : Matrix H H R) ⊗ₖ M)

def onSides (B : Type*) [DecidableEq B] (M : Matrix (I × K) (I' × K') R) :
    Matrix ((I × B) × K) ((I' × B) × K') R :=
  reindex (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (onLast B M)

variable {J'' K'' : Type*}

lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]

lemma onLast_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onLast I (M * N) = onLast I M * onLast I N := by
  simp [onLast, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul]

lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]

lemma onLast_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onLast I (1 : Matrix (J × K) (J × K) R) = 1 := by
  simp [onLast]

lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]

lemma onSides_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onSides I (M * N) = onSides I M * onSides I N := by
  simp only [onSides, reindex_apply, submatrix_mul_equiv, onLast_mul]

lemma map_onSides [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f) := by
  ext
  simp [onSides_apply, apply_ite f]

lemma onSides_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onSides I (1 : Matrix (J × K) (J × K) R) = 1 := by
  rw [onSides, onLast_one, reindex_apply, submatrix_one_equiv]

end Tensor

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- At each end we have a period matrix for each embedding, as well as
a modular change of basis orienting the sheet labels. -/
structure Endpoint (ι : Type) [DecidableEq ι] [Fintype ι] where
  period : GQ → GL ι ℂ
  orient : GQ → (n : ℕ) → [NeZero n] → GL ι (ZMod n)

/-- Data specifying a desired path transfer and the allowed transports.
Here `target` is the transport matrix in Betti coordinates at the chosen
high embedding. The approximation to this specific transport is required
only at the chosen embedding. -/
structure Transition (ι : Type) [DecidableEq ι] [Fintype ι] where
  K : IntermediateField ℚ ℂ
  valid : GQ → Prop
  grade : ι → ℕ
  src : Endpoint ι
  dst : Endpoint ι
  /-- z-coordinate of start minus z-coordinate of finish. -/
  delta : qbar
  target : GL ι ℤ
  moves : GQ → Set (GL ι ℤ)

def Transition.dR (t : Transition ι) (σ : GQ) (g : GL ι ℤ) : GL ι ℂ :=
  t.dst.period σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g *
    (t.src.period σ)⁻¹

def Transition.step (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n] (g : GL ι ℤ) :
    GL ι (ZMod n) :=
  (t.dst.orient σ n)⁻¹ * GeneralLinearGroup.map (Int.castRingHom _) g *
    t.src.orient σ n

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Polynomial matrices, using coordinates for the inverse as well as
the matrix itself. -/
abbrev Poly (ι J : Type) := Matrix J J (MvPolynomial (Bool × ι × ι) ℤ)

def run {R : Type} [CommRing R] (p : Poly ι J) (g : GL ι R) : Matrix J J R :=
  p.map (MvPolynomial.aeval (glEntries g))

omit [Fintype J] [DecidableEq J] in
lemma map_run {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Poly ι J) (g : GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g) := by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm

/-- Test representations: only need the homomorphism law on
unitriangular matrices, over ℂ. -/
structure Test (grade : ι → ℕ) (d : ℕ) (p : Poly ι J) : Prop where
  degree (i j) : (p i j).totalDegree ≤ d
  norm (i j) : ‖p i j‖ ≤ Real.exp d
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  one : run p (1 : GL ι ℂ) = 1
  mul (g h : GL ι ℂ) :
    g.val.BlockUnitriangular grade → h.val.BlockUnitriangular grade →
    run p (g * h) = run p g * run p h

/-- Formal matrix used at an endpoint. -/
abbrev Hol (ι : Type) [DecidableEq ι] [Fintype ι] := GL ι (PowerSeries qbar)

/-- Arithmetic conditions for an endpoint. -/
structure Light (t : Transition ι) (c : ℕ) (h : Hol ι) : Prop where
  upper : h.val.BlockUnitriangular t.grade
  /-- Centered holonomy. -/
  constant : GeneralLinearGroup.map PowerSeries.constantCoeff h = 1
  inField (v) (j : ℕ) :
    qbar.val (PowerSeries.coeff j (glEntries h v)) ∈ t.K
  height (N : ℕ) :
    Arith.affineHeight (fun i : (Bool × ι × ι) × Fin N =>
      PowerSeries.coeff i.2 (glEntries h i.1)) ≤ (c : ℝ) * N

/-- Sheet register. -/
abbrev Sheet (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) :=
  GL ι (ZMod n)

/-- Coupled transport: simultaneously update sheet label and representation. -/
def simultaneous (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n]
    (p : Poly ι J) (g : GL ι ℤ) :
    Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  Matrix.of fun (u', i') (u, i) =>
    if u' = t.step σ n g * u then run p (t.dR σ g) i' i else 0

def IsSmall (b : ℕ) (g : GL ι ℤ) : Prop := ∀ v, (glEntries g v).natAbs ≤ b

variable {n m l : ℕ} [NeZero n]

/-- Enter the representation on the two sides of the scalar gate.
The series `h` at the input goes from the center, `h'` at the output
to the center. -/
def sandwich (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    Matrix ((Sheet ι n × J) × Fin m) ((Sheet ι n × J) × Fin l) qbar :=
  onLast (Sheet ι n) (jetMat m (run p h')) *
    onSides J F *
    onLast (Sheet ι n) (jetMat l (run p h))

lemma map_sandwich {S : Type} [CommRing S] (f : qbar →+* S)
    (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))) := by
  simp only [sandwich, Matrix.map_mul, map_onLast, map_onSides, ← map_run, jetMat_map]

def emb (σ : GQ) : qbar →+* ℂ := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom

@[simp] lemma emb_apply (σ : GQ) (x : qbar) : emb σ x = (σ x : ℂ) := rfl

/-- One realization at the given precision, modulus and jet length.
The intermediate length `l` differs by a bounded factor. -/
structure Realization (t : Transition ι) (h h' : Hol ι)
    (k c n a m : ℕ) [NeZero n] where
  l : ℕ
  le : l ≤ c * m
  ge : m ≤ l
  F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar
  height :
    Arith.affineHeight (fun i : (Sheet ι n × Fin m) × (Sheet ι n × Fin l) =>
      F i.1 i.2) ≤ c * m * Real.log n
  invariant (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (F (u', b') (u, b)) =
      F (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b)
  model {J : Type} [Fintype J] [DecidableEq J] {p : Poly ι J} {d b : ℕ} (σ : GQ) :
    1 ≤ d → (n * a)^c * d ≤ m → Test t.grade d p → t.valid σ → 2 ≤ b → b ≤ a →
      ∃ T, (σ = 1 → T = simultaneous t σ n p t.target) ∧
        Curves.Continuation.HasModel (c*m) (-(b*m))
          (Fintype.card (Sheet ι n × J) * (m : ℝ) / b) (-(k*m))
          (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g})
          (emb σ t.delta) T ((sandwich p h h' F).map (emb σ))

/-- Packet availability.

* `k` an arbitrary fixed low-mode precision exponent
* `c` cost constant, may depend on all the fixed data
* `n` growing modulus used for the sheets
* `a` a growing localization rate (rank fraction and secondary precision)
* `m` base jet length
* if `Q`, quantitative thresholds

Both endpoint series can be fixed as `n`, `a` and `m` vary.
The scalar gate for any such `n`, `a` and sufficiently large `m` is
over qbar, Galois equivariant under the subgroup fixing the base.
Its analytic models work for *any* representation in the degree budget.
-/
def Available (t : Transition ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ (c : ℕ) (h h' : Hol ι),
    2 ≤ c ∧ Light t c h ∧ Light t c h' ∧
      ∀ {n a : ℕ} [NeZero n], 2 ≤ n → 2 ≤ a →
        ∃ b : ℕ, (Q → b = 0) ∧ ∀ {m}, (n * a)^c ≤ m → b ≤ m →
          Nonempty (Realization t h h' k c n a m)

end OAI.NumberTheory.Transcendence.Arc
