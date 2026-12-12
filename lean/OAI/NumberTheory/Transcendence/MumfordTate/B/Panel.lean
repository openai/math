module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Grid
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Epsilon
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Station
public import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrBound
import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrAction
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular

/-!
# A packet panel

The sector for fixed memory entry of a station, running in the
extra variables U. (This makes an affine reader depend affinely
on U.) Equivariance here is for translations in *all* variables
except memory and ε; the translations themselves may have coefficients
in any commutative ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open PolyAction L
open scoped Matrix Kronecker

variable {T F U R S : Type}

/-- Slopes, constant, writer (in order F,U). -/
abbrev Knob (F U : Type) := Option (F ⊕ U) ⊕ F
abbrev Settings (F U R : Type) := Knob F U → R

namespace Settings

def c (z : Settings F U R) : R := z (.inl none)
def s (z : Settings F U R) (i) := z (.inl (some i))
def w (z : Settings F U R) (i) := z (.inr i)

def set (c : R) (s : F ⊕ U → R) (w : F → R) : Settings F U R
  | .inl none => c
  | .inl (some i) => s i
  | .inr i => w i

variable [CommRing R] [CommRing S] [Fintype U] (z : Settings F U R)

def put (u : U → R) : Instr F R :=
  ⟨z.s ∘ Sum.inl, z.c + (z.s ∘ Sum.inr) ⬝ᵥ u, z.w⟩

lemma map_put (f : R →+* S) (u : U → R) :
    (z.put u).map f = put (f ∘ z) (f ∘ u) := by
  ext <;> simp [put, s, c, w, dotProduct]

variable [Fintype F]

/-- Alter the reader by translating variables. -/
def tick (h : F ⊕ U → R) : Settings F U R :=
  set (z.c + z.s ⬝ᵥ h) z.s z.w

lemma map_tick (f : R →+* S) (h : F ⊕ U → R) :
    f ∘ z.tick h = tick (f ∘ z) (f ∘ h) := by
  funext i; rcases i with ( (_|_) | _ )
  · simp [tick, set, c, s, dotProduct]
  · rfl
  · rfl

lemma put_tick (h : F ⊕ U → R) (u : U → R) (y : F → R) :
    (z.put (u + h ∘ Sum.inr)).read (y + h ∘ Sum.inl) =
      ((z.tick h).put u).read y := by
  simp only [put, Instr.read, dotProduct_add]
  simp only [tick, c, s, set, dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  abel

end Settings

/-- Degrees in the ordinary and extra variables. -/
structure Shape where
  d : ℕ
  w : ℕ

namespace Shape

abbrev rows (F U : Type) (s : Shape) := Mon U s.w × Mon F s.d

variable [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]

variable (F U) in
def shift (s : Shape) : Unipotent (F ⊕ U) (s.rows F U) where
  wt i := ↑(i.1.val.degree + i.2.val.degree)
  atX h := (pull _ 1 (h ∘ Sum.inr)) ⊗ₖ pull _ 1 (h ∘ Sum.inl)
  map_atX f x := by
    rw [map_tensor, map_pull, map_pull,
        Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.map_one _ (map_zero f) (map_one f)]
    rfl
  zero := by simp
  add x y := by rw [← Matrix.mul_kronecker_mul, pull_mul, pull_mul,
    mul_one, mul_one, Matrix.one_mulVec, Matrix.one_mulVec]; rfl
  diag x i := by simp [pull]
  offDiag := by
    intro _ _ x i j ne le
    by_contra hp
    rw [Matrix.kroneckerMap_apply, pull, pull,
      Matrix.transpose_apply, Matrix.transpose_apply] at hp
    have hl := left_ne_zero_of_mul hp
    have hr := right_ne_zero_of_mul hp
    have hL := degree_le_of_affMat hl
    have hR := degree_le_of_affMat hr
    rw [affMat_shift_of_degree_le _ (by omega)] at hl hr
    split at hl <;> split at hr <;> try contradiction
    exact ne (Prod.ext (by symm; assumption) (by symm; assumption))

variable [CommRing R] (s : Shape)

lemma cap_shift (h : F ⊕ U → R) (u : U → R) :
    cap _ (evalVec _ u) * (s.shift F U).atX h =
      pull s.d 1 (h ∘ Sum.inl) * cap _ (evalVec _ (u + h ∘ Sum.inr)) := by
  dsimp only [shift]
  rw [cap_tensor, vecMul_pull, Matrix.one_mulVec]

open MvPolynomial

omit [DecidableEq U] in
lemma cap_coeff {J : Type} (A : Matrix (s.rows F U) J R)
    (i : s.rows F U) (j) :
    coeff i.1.val ((cap (Mon F s.d) (evalVec s.w (X (σ:=U) (R:=R))) * A.map (C (σ:=U))) i.2 j) = A i j := by
  classical
  simp only [cap_mul, evalVec_eq, monoEval_X, Matrix.map_apply, coeff_sum,
    mul_comm _ (C _), coeff_C_mul, coeff_monomial, Mon.val_injective.eq_iff]
  simp

omit [DecidableEq U] in
lemma cap_ext {J : Type} {A B : Matrix (s.rows F U) J R}
    (h : cap _ (evalVec _ X) * A.map C = cap _ (evalVec _ X) * B.map C) : A = B := by
  ext i j
  rw [← cap_coeff s A, ← cap_coeff s B, h]

end Shape

/-- A single memory entry. -/
structure Panel (T F : Type) (s t : Shape) where
  op : Op T F
  mem₀ : Mon (T ⊕ F) s.d
  mem₁ : Mon (T ⊕ F) t.d

def Shape.Fits (s t : Shape) : Prop := 2*s.d ≤ t.d ∧ s.w + 4*s.d ≤ t.w

namespace Panel
variable [Fintype F] [Fintype U] [CommRing R] [CommRing S]
  {s t : Shape} (p : Panel T F s t)

def feed (z : Settings F U R) (u : U → R) (a : R) :
    Matrix (Mon F t.d) (Mon F s.d) R :=
  bR ((z.put u).mat p.op a s.d t.d) p.mem₁ p.mem₀

lemma map_feed (z : Settings F U R) (u : U → R) (a : R) (f : R →+* S) :
    (p.feed z u a).map f = p.feed (f ∘ z) (f ∘ u) (f a) := by
  unfold feed
  rw [← Settings.map_put, ← Instr.map_mat]
  rfl

lemma fee_feed {f : Fee R} {D E : ℕ} {z : Settings F U R} {u : U → R} {a : R}
    (hz : ∀ i, f.Hit D (z i)) (hu : ∀ i, f.Hit E (u i)) (ha : f.Hit D a) :
    f.Mat (4*s.d*(D+E)) (p.feed z u a) := by
  intro i j
  refine Instr.fee_mat _ (I := z.put u) ?_ ?_ ?_ (ha.up (by omega)) _ _ (i,_) (j,_)
  · exact fun _ => (hz _).up (by omega)
  · change f.Hit _ (z.c + _)
    exact ((hz _).up (by omega)).add (Fee.hit_sum fun i _ => (hz _).mul (hu i))
  · exact fun _ => (hz _).up (by omega)

section extra
open MvPolynomial
variable (z : Settings F U R) (a : R)

/-- Feed one monomial. -/
def send (i : Mon F t.d) (j : s.rows F U) : MvPolynomial U R :=
  p.feed (C ∘ z) X (C a) i j.2 * monomial j.1.val 1

/-- Updated coefficients in both the extra and ordinary variables. -/
def up : Matrix (t.rows F U) (s.rows F U) R :=
  Matrix.of fun i j => coeff i.1.val (p.send z a i.2 j)

lemma map_send (f : R →+* S) (i j) :
    map f (p.send z a i j) = p.send (f ∘ z) (f a) i j := by
  simp only [send, map_mul, map_monomial, map_one]
  rw [← Matrix.map_apply (f := map f), map_feed]
  simp [Function.comp_def]

lemma map_up (f : R →+* S) :
    (p.up z a).map f = p.up (f ∘ z) (f a) := by
  ext
  simp [up, ← map_send, coeff_map]

lemma eval_send (u : U → R) (i j) :
    eval u (p.send z a i j) = p.feed z u a i j.2 * evalVec _ u j.1 := by
  simp only [send, map_mul, eval_monomial, one_mul]
  congr 1
  rw [← Matrix.map_apply (f := eval u), map_feed]
  simp [Function.comp_def]

lemma degree_send (i j) :
    (p.send z a i j).totalDegree ≤ s.w + 4*s.d := by
  rw [add_comm, send]
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_
    ((totalDegree_monomial_le ..).trans j.1.le))
  convert p.fee_feed (f := Fee.mvDegree R U) (D := 0) (E := 1) (z := C ∘ z)
    (fun i => (totalDegree_C (z i)).le) (u := X)
    (fun i => show totalDegree _ ≤ 1 by
      simpa [X] using totalDegree_monomial_le (Finsupp.single i 1) (1 : R))
    (totalDegree_C a).le i j.2 using 1
  rw [zero_add, mul_one]
  rfl

lemma cap_up [DecidableEq F] (u : U → R) (fits : s.Fits t) :
    cap _ (evalVec _ u) * p.up z a = p.feed z u a * cap _ (evalVec _ u) := by
  ext i j
  rw [cap_mul, mul_cap, ← eval_send, ← coeffVec_dotProduct u
    ((p.degree_send ..).trans fits.2), dotProduct_comm]
  rfl

variable {z a}
lemma fee_up {f : Fee R} {D : ℕ}
    (hz : ∀ i, f.Hit D (z i)) (ha : f.Hit D a) :
    f.Mat (4*s.d*D) (p.up z a) := by
  classical
  intro i j
  have h := p.fee_feed (z := C ∘ z) (fun i => (hz i).polynomial_C)
    f.polynomial_X ha.polynomial_C i.2 j.2
  have g : (f.polynomial U).Hit 0 (monomial j.1.val 1) := by
    intro l
    have e : MvPolynomial.coeff l (monomial j.1.val (1 : R)) =
        (if j.1.val = l then 1 else 0) := MvPolynomial.coeff_monomial l j.1.val 1
    rw [e]
    split
    · exact f.one
    · exact f.zero
  exact h.mul g i.1.val

variable (z a) [Fintype T] [DecidableEq F] [DecidableEq T]

lemma shift_feed (u : U → R) (h : F ⊕ U → R) (fits : s.Fits t) :
    pull _ 1 (h ∘ Sum.inl) * p.feed z (u + h ∘ Sum.inr) a =
      p.feed (z.tick h) u a * pull _ 1 (h ∘ Sum.inl) := by
  unfold feed
  rw [← bR_out, ← bR_in, Instr.equivariant (I := (z.tick h).put u) _ _ fits.1]
  · intro y; rw [Matrix.one_mulVec, Settings.put_tick]
  · rw [Matrix.one_mulVec]; rfl

lemma shift_up [DecidableEq U] (h : F ⊕ U → R) (fits : s.Fits t) :
    (t.shift F U).atX h * p.up z a =
      p.up (z.tick h) a * (s.shift F U).atX h := by
  apply t.cap_ext
  rw [Matrix.map_mul, Matrix.map_mul, Unipotent.map_atX, Unipotent.map_atX,
    map_up, map_up, Settings.map_tick]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Shape.cap_shift, Matrix.mul_assoc,
    cap_up _ _ _ _ fits, cap_up _ _ _ _ fits, ← Matrix.mul_assoc,
    shift_feed _ _ _ _ _ fits]
  simp only [Matrix.mul_assoc, Shape.cap_shift]

end extra

open Polynomial
variable (z : Settings F U R)

lemma degree_up {w : Settings F U R[X]} {a : R[X]} {D : ℕ}
    (hz : ∀ i, (w i).natDegree ≤ D) (ha : a.natDegree ≤ D) (i j) :
    (p.up w a i j).natDegree ≤ 4*s.d*D :=
  p.fee_up (f := Fee.degree R) hz ha i j

lemma degree_up_X (i j) :
    (p.up (C ∘ z) X i j).natDegree ≤ 4*s.d := by
  simpa using p.degree_up (D := 1) (w := C ∘ z) (fun _ => by simp) natDegree_X_le i j

/-- Coefficient in the station parameter. -/
def piece (n : ℕ) : Matrix (t.rows F U) (s.rows F U) R :=
  (p.up (C ∘ z) X).map (fun a => a.coeff n)

lemma map_piece (f : R →+* S) (n : ℕ) :
    (p.piece z n).map f = p.piece (f ∘ z) n := by
  have e := p.map_up (C ∘ z) X (mapRingHom f)
  simp [Function.comp_def] at e
  ext i j
  simp only [piece, Function.comp_def, ← e, Matrix.map_apply]
  exact (coeff_map ..).symm

lemma up_sum (a : R) {d : ℕ} (hd : 4*s.d < d) :
    p.up z a = ∑ n ∈ Finset.range d, a^n • p.piece z n := by
  have e := p.map_up (C ∘ z) X (evalRingHom a)
  simp [Function.comp_def] at e
  rw [← e]
  ext i j
  rw [Matrix.sum_apply, Matrix.map_apply]
  change eval a (p.up (C ∘ z) X i j) = _
  rw [eval_eq_sum_range' ((p.degree_up_X z i j).trans_lt hd)]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ (a^n)

lemma shift_piece [Fintype T] [DecidableEq T] [DecidableEq F] [DecidableEq U]
    (h : F ⊕ U → R) (n : ℕ) (fits : s.Fits t) :
    (t.shift F U).atX h * p.piece z n =
      p.piece (z.tick h) n * (s.shift F U).atX h := by
  have e := p.shift_up (C ∘ z) X (C ∘ h) fits
  rw [← Settings.map_tick, ← Unipotent.map_atX, ← Unipotent.map_atX] at e
  ext i j
  simpa [piece, Matrix.mul_apply, coeff_C_mul, coeff_mul_C, finsetSum_coeff] using
    congrArg (·.coeff n) (congrFun (congrFun e i) j)

end Panel

/-! ### With ε -/

open Polynomial

/-- An ε-deformed panel input: `some` holds the ordinary settings,
`none` the amount of ε^r to add in the constant. -/
abbrev Deck (F U R : Type) := Option (Knob F U) → R

namespace Deck

variable [CommRing R] [CommRing S] (z : Deck F U R) (r : ℕ)

def turn (ε : R) : Settings F U R
  | .inl none => z (some (.inl none)) + z none * ε ^ r
  | .inl (some i) => z (some (.inl (some i)))
  | .inr i => z (some (.inr i))

lemma map_turn (f : R →+* S) (ε : R) :
    f ∘ z.turn r ε = turn (f ∘ z) r (f ε) := by
  funext i; rcases i with ((_|_)|_) <;> simp [turn]

def poly : Settings F U R[X] :=
  turn (C ∘ z) r X

lemma subs (f : R[X] →+* S) :
    f ∘ z.poly r = turn (f ∘ C ∘ z) r (f X) :=
  map_turn ..

lemma map_poly (f : R →+* S) :
    mapRingHom f ∘ z.poly r = poly (f ∘ z) r := by
  rw [subs]
  simp [Function.comp_def, poly]

lemma degree (k) : (z.poly r k).natDegree ≤ r := by
  rcases k with ((_|_)|_) <;> simp [poly, turn]
  refine natDegree_mul_le.trans ?_
  simpa using natDegree_X_pow_le (R := R) r

end Deck

abbrev Shape.pack (F U : Type) (s : Shape) (l : ℕ) := Fin l × s.rows F U

namespace Panel

variable [Fintype F] [Fintype U] [CommRing R] [CommRing S]
  {s t : Shape} (p : Panel T F s t)
  (r m l : ℕ) (z : Deck F U R)

def run (a : R) : Matrix (t.pack F U m) (s.pack F U l) R :=
  Eps.expand m l (p.up (z.poly r) (C a))

def runPiece (n : ℕ) : Matrix (t.pack F U m) (s.pack F U l) R :=
  Eps.expand m l (p.piece (z.poly r) n)

lemma map_run (a : R) (f : R →+* S) :
    (p.run r m l z a).map f = p.run r m l (f ∘ z) (f a) := by
  have e := p.map_up (z.poly r) (C a) (mapRingHom f)
  rw [Deck.map_poly] at e
  simpa [run, Eps.map_expand] using congrArg (Eps.expand m l) e

lemma map_runPiece (n : ℕ) (f : R →+* S) :
    (p.runPiece r m l z n).map f = p.runPiece r m l (f ∘ z) n := by
  unfold runPiece
  rw [← Deck.map_poly, ← map_piece, Eps.map_expand]
  rfl

lemma run_sum (a : R) {d : ℕ} (hd : 4*s.d < d) :
    p.run r m l z a = ∑ n ∈ Finset.range d, a^n • p.runPiece r m l z n := by
  unfold run runPiece
  rw [up_sum _ _ _ hd]
  simp only [Eps.expand_sum, ← map_pow, Eps.expand_smul]

variable {r m l} (a : R)

lemma fits_run (h : 4*s.d*r + l ≤ m) :
    Eps.Fits m l (p.up (z.poly r) (C a)) :=
  fun i j => (Nat.add_le_add_right (p.degree_up (a := C a) (z.degree r) (by simp) i j) l).trans h

variable [DecidableEq U] [DecidableEq F]

lemma run_include (h : 4*s.d*r + l ≤ m) {q : ℕ} (hq : l ≤ q) :
    (Eps.cut R q m ⊗ₖ 1) * p.run r m l z a =
      p.run r q q z a * (Eps.cut R q l ⊗ₖ 1) :=
  (p.fits_run z a h).includeLeft hq

lemma run_project {q : ℕ} (hq : q ≤ m) :
    (Eps.cut R q m ⊗ₖ 1) * p.run r m l z a =
      p.run r q q z a * (Eps.cut R q l ⊗ₖ 1) :=
  Eps.project hq _

lemma run_cap (u : U → R) (ε : R)
    (fits : s.Fits t) (h : 4*s.d*r + l ≤ m) :
    endCap _ m _ u ε * p.run r m l z a =
      p.feed (z.turn r ε) u a * endCap _ l _ u ε := by
  rw [endCap_factor, Matrix.mul_assoc, run, (p.fits_run z a h).cap_through,
    map_up, Deck.subs, ← Matrix.mul_assoc, cap_up _ _ _ _ fits,
    Matrix.mul_assoc, ← endCap_factor]
  simp [Function.comp_def]

end Panel

end OAI.NumberTheory.Transcendence.MumfordTate.B
