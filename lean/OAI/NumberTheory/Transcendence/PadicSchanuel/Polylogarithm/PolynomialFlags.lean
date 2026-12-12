module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PolyAction MvPolynomial Matrix

local notation "τ" => tatePeriod
variable {Q A B : Type*}

/-! ### Normalized exponential -/

def spin (z : ℂ) := Complex.exp (τ * z)

lemma spin_add (z t : ℂ) : spin (z+t) = spin z * spin t := by
  rw [spin, mul_add, Complex.exp_add]; rfl

lemma spin_sub (z t : ℂ) : spin (z-t) = spin z / spin t := by
  rw [spin, mul_sub, Complex.exp_sub]; rfl

@[simp] lemma spin_neg (z : ℂ) : spin (-z) = (spin z)⁻¹ := by simp [spin, Complex.exp_neg]
@[simp] lemma spin_zero : spin 0 = 1 := by simp [spin]
@[simp] lemma spin_one : spin 1 = 1 := by simp [spin]
@[simp] lemma spin_ne (z : ℂ) : spin z ≠ 0 := Complex.exp_ne_zero _

lemma spin_nat (n : ℕ) (z : ℂ) : spin (n*z) = spin z ^ n := by
  simp [spin, mul_left_comm τ, Complex.exp_nat_mul]

lemma spin_int (n : ℤ) (z : ℂ) : spin (n*z) = spin z ^ n := by
  simp [spin, mul_left_comm τ, Complex.exp_int_mul]

@[simp] lemma spin_intCast (n : ℤ) : spin n = 1 := by simpa using spin_int n 1
@[simp] lemma spin_natCast (n : ℕ) : spin n = 1 := by simpa using spin_nat n 1

lemma spin_eq_one {z : ℂ} : spin z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [spin, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm τ]
  exact mul_left_inj' tatePeriod_ne_zero

lemma spin_eq {z t : ℂ} : spin z = spin t ↔ ∃ n : ℤ, z = t + n := by
  rw [← div_eq_one_iff_eq (spin_ne t), ← spin_sub, spin_eq_one]
  simp [sub_eq_iff_eq_add']

@[fun_prop] lemma continuous_spin : Continuous spin := by unfold spin; fun_prop

lemma spin_log {z : ℂ} (h : z ≠ 0) : spin (Complex.log z / τ) = z := by
  rw [spin, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.exp_log h]

lemma spin_sum (s : Finset Q) (f : Q → ℂ) :
    spin (∑ i ∈ s, f i) = ∏ i ∈ s, spin (f i) := by
  simp [spin, Finset.mul_sum, Complex.exp_sum]

section dot

variable [CommSemiring A] (a : Q →₀ ℕ) (x : Q → A)

def dot (a : Q →₀ ℕ) (x : Q → A) : A := Finsupp.weight x a

lemma dot_sum_support : dot a x = ∑ i ∈ a.support, a i * x i := by
  simp [dot, Finsupp.weight_apply, Finsupp.sum]

lemma dot_sum [Fintype Q] : dot a x = ∑ i, a i * x i := by
  rw [dot_sum_support]
  exact Finsupp.sum_fintype a (fun i n => n * x i) (by simp)

lemma dot_add (y) : dot a (x+y) = dot a x + dot a y := by
  simp [dot_sum_support, mul_add, Finset.sum_add_distrib]

lemma add_dot (b) : dot (a+b) x = dot a x + dot b x := map_add ..

@[simp] lemma dot_zero : dot a (0 : Q → A) = 0 := by simp [dot_sum_support]

@[simp] lemma zero_dot : dot 0 x = 0 := map_zero ..

@[simp] lemma single_dot (i : Q) (n : ℕ) : dot (Finsupp.single i n) x = n * x i := by
  simp [dot, Finsupp.weight_single]

lemma dot_smul (c : A) : dot a (c • x) = c * dot a x := by
  simp [dot_sum_support, Finset.mul_sum, mul_left_comm c]

lemma map_dot {F : Type*} [CommSemiring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) : φ (dot a x) = dot a (φ ∘ x) := by
  simp [dot_sum_support]

lemma spin_dot (ℓ : Q → ℂ) : spin (dot a ℓ) = monoEval a (spin ∘ ℓ) := by
  rw [dot_sum_support, spin_sum]
  simp_rw [spin_nat]
  rfl

lemma dot_single [Fintype Q] [DecidableEq Q] (i : Q) (b : A) :
    dot a (Pi.single i b) = a i * b := by
  simp [dot_sum, Pi.single_apply, mul_ite]

end dot

lemma dot_sub [CommRing A] (a : Q →₀ ℕ) (x y : Q → A) :
    dot a (x-y) = dot a x - dot a y := by
  simp [dot_sum_support, mul_sub, Finset.sum_sub_distrib]

/-! ### Polylog tape -/

export OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation (li)

/-- Input tape; the actual weight of each letter has a further
factor of `(r-1)!` not stored on the tape. -/
abbrev MonomialWeights (Q : Type*) := MvPolynomial Q ℤ

def factor (r j : ℕ) (m : ℂ) : ℂ :=
  (r-1).factorial * (li (r-j) m / τ ^ (r-j)) / j.factorial

/-- Centered Taylor lift. Argument `q` here uses the torus coordinates,
not logs. Variables of result stand for increments to normalized log. -/
def qLift (r : ℕ) (t : MonomialWeights Q) (q : Q → ℂ) : MvPolynomial Q ℂ :=
  ∑ a ∈ t.support, C (↑(t.coeff a) : ℂ) *
    ∑ j ∈ Finset.range r, C (factor r j (monoEval a q)) * dot a X ^ j

def lift (r : ℕ) (t : MonomialWeights Q) (ℓ : Q → ℂ) : MvPolynomial Q ℂ :=
  qLift r t (spin ∘ ℓ)

/-! ### Translation on polynomials -/

section

variable [CommRing A] [Fintype Q] [DecidableEq Q]

/-- Columns expand `(X - v)^j`. -/
def center (d : ℕ) (v : Q → A) : Matrix (Mon Q d) (Mon Q d) A :=
  (affMat d 1 (-v))ᵀ

@[simp] lemma center_zero (d) : center d (0 : Q → A) = 1 := by simp [center]

lemma center_add (d) (v w : Q → A) : center d (v+w) = center d v * center d w := by
  simp only [center, ← transpose_mul, affMat_mul, mul_one, one_mulVec, neg_add]

end

/-! ### Polylog flag -/

/-- Shape of a polylog wire; finite index data.

* `Q` coordinates
* `Y` variables for the polynomial input
* `S` scalar inputs
* `O` polynomial outputs
* `R` total index and output degree bound
* `d` polynomial input degree bound
* `D` index offset of polynomial input
* `sel` selection of coordinates (not required to be injective)
* `index` scalar indices, positive (as is `D`)
-/
structure Shape where
  Q : Type
  Y : Type
  S : Type
  O : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  [finY : Fintype Y]
  [decY : DecidableEq Y]
  [finS : Fintype S]
  [decS : DecidableEq S]
  [finO : Fintype O]
  [decO : DecidableEq O]
  sel : Y → Q
  R : ℕ
  d : ℕ
  D : ℕ
  D_pos : 0 < D
  poly_le : D + d ≤ R
  index : S → ℕ
  index_pos : ∀ i, 0 < index i
  index_le : ∀ i, index i ≤ R

namespace Shape

attribute [instance] finQ decQ finY decY finS decS finO decO

variable (s : Shape)

/-- Polynomial input indices -/
abbrev Pin := Mon s.Y s.d

abbrev In := s.S ⊕ s.Pin

abbrev Out := s.O × Mon s.Q s.R

abbrev Wire := s.Out ⊕ s.In

/-- Index of input monomials and scalar inputs. Also, when
viewed as indexing operations, the order of the polylogs used. -/
def level : s.In → ℕ := Sum.elim s.index (fun j => s.D + j.val.degree)

def idx : s.Wire → ℕ := Sum.elim (fun j => j.2.val.degree) s.level

/-- Grade (index reversed). Higher = receives via upper triangular monodromy. -/
def grade (i : s.Wire) := s.R - s.idx i

@[simp] lemma level_inl (i) : s.level (.inl i) = s.index i := rfl
@[simp] lemma level_inr (j) : s.level (.inr j) = s.D + j.val.degree := rfl

@[simp] lemma idx_inl (j) : s.idx (.inl j) = j.2.val.degree := rfl
@[simp] lemma idx_inr (i) : s.idx (.inr i) = s.level i := rfl

lemma level_pos (i) : 0 < s.level i := by
  cases i
  · exact s.index_pos _
  · exact lt_of_lt_of_le s.D_pos (Nat.le_add_right ..)

lemma level_le (i) : s.level i ≤ s.R := by
  rcases i with i | j
  · exact s.index_le _
  · exact (Nat.add_le_add_left j.le _).trans s.poly_le

lemma idx_le (i) : s.idx i ≤ s.R := by
  rcases i with i | i
  · exact i.2.le
  · exact s.level_le _

lemma grade_le (i) : s.grade i ≤ s.R := Nat.sub_le ..

lemma grade_add_idx (i) : s.grade i + s.idx i = s.R := Nat.sub_add_cancel (s.idx_le i)

/-! ### Codes -/

/-- MonomialWeights per output and route. -/
abbrev Code := s.O → s.In → MonomialWeights s.Q

def support (c : s.Code) : Finset (s.Q →₀ ℕ) :=
  Finset.univ.biUnion fun o => Finset.univ.biUnion fun j => (c o j).support

def active (c : s.Code) (i : s.Q) : Finset (s.Q →₀ ℕ) :=
  (s.support c).filter (fun a => a i ≠ 0)

lemma mem_support {c : s.Code} {a} :
    a ∈ s.support c ↔ ∃ o j, a ∈ (c o j).support := by simp [support]

lemma support_subset (c : s.Code) (o j) : (c o j).support ⊆ s.support c :=
  fun _ h => s.mem_support.mpr ⟨o, j, h⟩

lemma mem_active {c : s.Code} {i a} :
    a ∈ s.active c i ↔ a ∈ s.support c ∧ a i ≠ 0 :=
  Finset.mem_filter

@[simp] lemma support_zero : s.support 0 = ∅ := by ext; simp [mem_support]

@[simp] lemma active_zero (i) : s.active 0 i = ∅ := by simp [active]

/-! ### Algebraic model -/

variable [CommRing A]

open scoped Kronecker

def outMat (v : s.Q → A) : Matrix s.Out s.Out A :=
  1 ⊗ₖ center s.R v

def inMat (v : s.Q → A) : Matrix s.In s.In A :=
  fromBlocks 1 0 0 (center s.d (v ∘ s.sel))

def transMat (v : s.Q → A) : Matrix s.Wire s.Wire A :=
  fromBlocks (s.outMat v) 0 0 (s.inMat v)

lemma outMat_apply (v : s.Q → A) (i j : s.Out) :
    s.outMat v i j = if i.1 = j.1 then center s.R v i.2 j.2 else 0 := by
  simp [outMat, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] lemma outMat_zero : s.outMat (0 : s.Q → A) = 1 := by
  rw [outMat, center_zero, one_kronecker_one]

lemma outMat_add (v w : s.Q → A) :
    s.outMat (v+w) = s.outMat v * s.outMat w := by
  simp only [outMat, center_add, ← mul_kronecker_mul, mul_one]

@[simp] lemma inMat_zero : s.inMat (0 : s.Q → A) = 1 := by
  rw [inMat, show (0 : s.Q → A) ∘ s.sel = 0 from rfl,
    center_zero, fromBlocks_one]

lemma inMat_add (v w : s.Q → A) :
    s.inMat (v+w) = s.inMat v * s.inMat w := by
  simp [inMat, fromBlocks_multiply, show (v+w) ∘ s.sel = v ∘ s.sel + w ∘ s.sel from rfl,
    center_add]

@[simp] lemma transMat_zero : s.transMat (0 : s.Q → A) = 1 := by
  rw [transMat, inMat_zero, outMat_zero, fromBlocks_one]

lemma transMat_add (v w : s.Q → A) :
    s.transMat (v+w) = s.transMat v * s.transMat w := by
  simp [transMat, fromBlocks_multiply, outMat_add, inMat_add]

/-- Change under increment of normalized logarithm. -/
def trans (v : s.Q → A) : GL s.Wire A where
  val := s.transMat v
  inv := s.transMat (-v)
  val_inv := by rw [← transMat_add, add_neg_cancel, transMat_zero]
  inv_val := by rw [← transMat_add, neg_add_cancel, transMat_zero]

lemma val_trans (v : s.Q → A) : (s.trans v).val = s.transMat v := rfl

@[simp] lemma trans_zero : s.trans (0 : s.Q → A) = 1 := Units.ext s.transMat_zero

lemma trans_add (v w : s.Q → A) :
    s.trans (v+w) = s.trans v * s.trans w := Units.ext (s.transMat_add v w)

lemma trans_neg (v : s.Q → A) : s.trans (-v) = (s.trans v)⁻¹ := Units.ext rfl

def scaleMat (χ : A) : Matrix s.Wire s.Wire A :=
  diagonal fun i => χ ^ s.grade i

@[simp] lemma scaleMat_one : s.scaleMat (1 : A) = 1 := by simp [scaleMat]

lemma scaleMat_mul (a b : A) : s.scaleMat (a*b) = s.scaleMat a * s.scaleMat b := by
  simp [scaleMat, mul_pow, diagonal_mul_diagonal]

/-- Scale (Tate action with global twist incorporated into the grades). -/
def scale (χ : Aˣ) : GL s.Wire A where
  val := s.scaleMat χ
  inv := s.scaleMat ↑χ⁻¹
  val_inv := by rw [← scaleMat_mul, Units.mul_inv, scaleMat_one]
  inv_val := by rw [← scaleMat_mul, Units.inv_mul, scaleMat_one]

lemma val_scale (χ : Aˣ) : (s.scale χ).val = s.scaleMat (χ : A) := rfl

@[simp] lemma scale_one : s.scale (1 : Aˣ) = 1 := Units.ext s.scaleMat_one

lemma scale_mul (a b : Aˣ) : s.scale (a*b) = s.scale a * s.scale b :=
  Units.ext (s.scaleMat_mul (a : A) (b : A))

lemma scale_inv (a : Aˣ) : s.scale a⁻¹ = (s.scale a)⁻¹ := Units.ext rfl

abbrev Lifts (A : Type*) [CommRing A] := s.O → s.In → MvPolynomial s.Q A

def Low (h : s.Lifts A) : Prop :=
  ∀ o i, (h o i).totalDegree < s.level i

/-- Differential operator pairing a family of lifts with the polynomial input. -/
def polyOp (h : s.Lifts A) (o : s.O) :
    MvPolynomial s.Y A →ₗ[A] MvPolynomial s.Q A where
  toFun p := ∑ i : s.Pin, h o (.inr i) * rename s.sel (hasse i.val p)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

lemma polyOp_apply (h : s.Lifts A) (o p) :
    s.polyOp h o p = ∑ i : s.Pin, h o (.inr i) * rename s.sel (hasse i.val p) := rfl

/-- Polynomial output of one input basis vector. -/
def spoke (h : s.Lifts A) (o : s.O) : s.In → MvPolynomial s.Q A :=
  Sum.elim (fun i => h o (.inl i)) (fun j => s.polyOp h o (monomial j.val 1))

@[simp] lemma spoke_inl (h : s.Lifts A) (o i) :
    s.spoke h o (.inl i) = h o (.inl i) := rfl

@[simp] lemma spoke_inr (h : s.Lifts A) (o j) :
    s.spoke h o (.inr j) = s.polyOp h o (monomial j.val 1) := rfl

lemma spoke_add (h k : s.Lifts A) (o i) :
    s.spoke (h+k) o i = s.spoke h o i + s.spoke k o i := by
  cases i
  · rfl
  · simp [polyOp_apply, add_mul, Finset.sum_add_distrib]

lemma spoke_smul (a : A) (h : s.Lifts A) (o i) :
    s.spoke (a • h) o i = a • s.spoke h o i := by
  cases i
  · rfl
  · simp [polyOp_apply, Finset.smul_sum]

def cross : s.Lifts A →ₗ[A] Matrix s.Out s.In A where
  toFun h := .of fun j i => coeff j.2.val (s.spoke h j.1 i)
  map_add' h k := by
    ext j i
    change coeff j.2.val (s.spoke (h + k) j.1 i) =
      coeff j.2.val (s.spoke h j.1 i) + coeff j.2.val (s.spoke k j.1 i)
    rw [spoke_add]
    exact (MvPolynomial.lcoeff A _).map_add _ _
  map_smul' _ _ := by ext; simp [spoke_smul]

lemma cross_apply (h : s.Lifts A) (j i) :
    s.cross h j i = coeff j.2.val (s.spoke h j.1 i) := rfl

def shearMat (h : s.Lifts A) : Matrix s.Wire s.Wire A :=
  fromBlocks 1 (s.cross h) 0 1

@[simp] lemma shearMat_zero : s.shearMat (0 : s.Lifts A) = 1 := by
  rw [shearMat, map_zero, fromBlocks_one]

lemma shearMat_add (h k : s.Lifts A) : s.shearMat (h+k) = s.shearMat h * s.shearMat k := by
  simp [shearMat, fromBlocks_multiply, add_comm]

def shear (h : s.Lifts A) : GL s.Wire A where
  val := s.shearMat h
  inv := s.shearMat (-h)
  val_inv := by rw [← shearMat_add, add_neg_cancel, shearMat_zero]
  inv_val := by rw [← shearMat_add, neg_add_cancel, shearMat_zero]

lemma val_shear (h : s.Lifts A) : (s.shear h).val = s.shearMat h := rfl

@[simp] lemma shear_zero : s.shear (0 : s.Lifts A) = 1 := Units.ext s.shearMat_zero

lemma shear_add (h k : s.Lifts A) : s.shear (h+k) = s.shear h * s.shear k :=
  Units.ext (s.shearMat_add h k)

lemma shear_neg (h : s.Lifts A) : s.shear (-h) = (s.shear h)⁻¹ := Units.ext rfl

lemma shear_commute (h k : s.Lifts A) : Commute (s.shear h) (s.shear k) :=
  show s.shear h * s.shear k = s.shear k * s.shear h from
    by rw [← shear_add, ← shear_add, add_comm]

/-- Frame matrix from logs and centered lifts (polynomials on log increments). -/
def model (ℓ : s.Q → A) (h : s.Lifts A) : GL s.Wire A :=
  s.trans ℓ * s.shear (-h)

lemma val_model (ℓ : s.Q → A) (h : s.Lifts A) :
    (s.model ℓ h).val =
      fromBlocks (s.outMat ℓ) (-(s.outMat ℓ * s.cross h)) 0 (s.inMat ℓ) := by
  simp [model, val_trans, val_shear, transMat, shearMat, fromBlocks_multiply]

lemma inv_model (ℓ : s.Q → A) (h : s.Lifts A) :
    (s.model ℓ h)⁻¹ = s.shear h * s.trans (-ℓ) := by
  rw [model, _root_.mul_inv_rev, shear_neg, inv_inv, trans_neg]

lemma val_inv_model (ℓ : s.Q → A) (h : s.Lifts A) :
    ((s.model ℓ h)⁻¹).val =
      fromBlocks (s.outMat (-ℓ)) (s.cross h * s.inMat (-ℓ)) 0 (s.inMat (-ℓ)) := by
  simp [inv_model, val_trans, val_shear, transMat, shearMat, fromBlocks_multiply]

@[simp] lemma model_zero (ℓ : s.Q → A) : s.model ℓ 0 = s.trans ℓ := by
  simp [model]

def lifts (c : s.Code) (ℓ : s.Q → ℂ) : s.Lifts ℂ :=
  fun o i => lift (s.level i) (c o i) ℓ

def flag (c : s.Code) (ℓ : s.Q → ℂ) : GL s.Wire ℂ :=
  s.model ℓ (s.lifts c ℓ)

@[simp] lemma lifts_zero (ℓ) : s.lifts 0 ℓ = 0 := by
  funext o i; simp [lifts, lift, qLift]

@[simp] lemma flag_zero (ℓ) : s.flag 0 ℓ = s.trans ℓ := by
  simp [flag]

lemma lifts_add_int (c : s.Code) (ℓ : s.Q → ℂ) (d : s.Q → ℤ) :
    s.lifts c (ℓ + fun j => (d j : ℂ)) = s.lifts c ℓ := by
  funext o i
  unfold lifts lift
  rw [show spin ∘ (ℓ + fun j => (d j : ℂ)) = spin ∘ ℓ by ext; simp [spin_add]]

lemma flag_add_int (c : s.Code) (ℓ : s.Q → ℂ) (d : s.Q → ℤ) :
    s.flag c (ℓ + fun j => (d j : ℂ)) =
      s.trans (fun j => (d j : ℂ)) * s.flag c ℓ := by
  unfold flag model
  rw [lifts_add_int, add_comm ℓ, trans_add, mul_assoc]

/-! ### Return action -/

/-- Correction tensor at a sheet. -/
def res (c : s.Code) (a : s.Q →₀ ℕ) (b : A) : s.Lifts A :=
  fun o i => C (↑((c o i).coeff a) : A) * (dot a X - C b) ^ (s.level i - 1)

/-- Single-letter monodromy shear with exponent. -/
def residue (c : s.Code) (a : s.Q →₀ ℕ) (b e : A) : GL s.Wire A :=
  s.shear (e • s.res c a b)

/-- Index for corrections, with sheet labels in `F`. -/
abbrev Sheet (c : s.Code) (i : s.Q) (F : Type*) := ↥(s.active c i) × F

variable [Fintype A] (c : s.Code) (i : s.Q)

/-- Combined correction tensor over a finite register ring `A`. -/
def headwind (δ : s.Sheet c i A → A) : s.Lifts A :=
  ∑ p, δ p • s.res c p.1 p.2

def G (δ : s.Sheet c i A → A) : GL s.Wire A :=
  s.shear (s.headwind c i δ)

@[simp] lemma headwind_zero : s.headwind (A := A) c i 0 = 0 := by
  simp [headwind]

lemma headwind_add (δ ε : s.Sheet c i A → A) :
    s.headwind c i (δ+ε) = s.headwind c i δ + s.headwind c i ε := by
  simp [headwind, add_smul, Finset.sum_add_distrib]

@[simp] lemma G_zero : s.G (A := A) c i 0 = 1 := by
  simp [G]

lemma G_add (δ ε : s.Sheet c i A → A) :
    s.G c i (δ+ε) = s.G c i δ * s.G c i ε := by
  rw [G, headwind_add, shear_add]; rfl

lemma G_neg (δ : s.Sheet c i A → A) :
    s.G c i (-δ) = (s.G c i δ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← G_add, neg_add_cancel, G_zero])

/-- Marking change to generator raised to `χ` and roots incremented
by `d` (in old-generator units). -/
def twist (χ : Aˣ) (d : s.Q → A) : GL s.Wire A :=
  s.scale χ⁻¹ * s.trans d

/-- Group of allowed return monodromies.
Only one translation direction; combined corrections `G` arbitrary. -/
def returns (c : s.Code) (i : s.Q) (A : Type*) [CommRing A] [Fintype A] :
    Subgroup (GL s.Wire A) :=
  Subgroup.closure
    (Set.range (fun d => s.trans (Pi.single i d)) ∪ Set.range (s.G c i))

lemma trans_mem_returns (d : A) :
    s.trans (Pi.single i d) ∈ s.returns c i A :=
  Subgroup.subset_closure (Set.mem_union_left _ ⟨d,rfl⟩)

lemma G_mem_returns (δ : s.Sheet c i A → A) :
    s.G c i δ ∈ s.returns c i A :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨δ,rfl⟩)

lemma returns_le {K : Subgroup (GL s.Wire A)}
    (ht : ∀ d, s.trans (Pi.single i d) ∈ K)
    (hg : ∀ δ, s.G c i δ ∈ K) :
    s.returns c i A ≤ K := by
  apply K.closure_le.mpr
  rintro _ (⟨d,rfl⟩ | ⟨δ,rfl⟩)
  · exact ht d
  · exact hg δ

end Shape

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
