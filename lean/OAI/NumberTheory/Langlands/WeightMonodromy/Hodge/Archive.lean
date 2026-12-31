module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Clash
public import OAI.NumberTheory.Langlands.SplitBook

/-!
# Interface for the archive

We package the outputs of arithmetic and of Jensen transfer needed jointly
for the two Hodge clashes.

An `Archive` comprises two `Boards` (initial slab and center), on a
common system of layouts and markers. A board includes a ring of virtual
scalar-word operators, a ring homomorphism to it from marker-indexed arrays
of coefficients, and on each layout a reading of signed flags indexed by
matrices over this ring into a CAT(0) cone.

Notation:

* X/Y/U: as for Blocks.
* J experiments in E (otherwise 0).
* Marker: a high slot. Layout: a translation of the high slots.
* Static cut: at each stage, specify an integer number of digits.
  Affects p powers and their sections.

Mass unit: a length-b scalar word.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

namespace Blocks
variable (B : Blocks p)

def ix (J : ℕ) : B.X ↪ B.Ax J := .inl

def iy (J : ℕ) : B.Y ↪ B.Ax J := .trans .inl .inr

def iu (J : ℕ) : B.U ↪ B.Ax J := .trans (.trans .inl .inr) .inr

def iz (J : ℕ) : Fin J ↪ B.Ax J := .trans (.trans .inr .inr) .inr

def someU : B.Y ↪ B.U := ⟨some, fun _ _ => Option.some.inj⟩

def noneU : Unit ↪ B.U := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim ..⟩

abbrev Sq (J : ℕ) (R : Type*) := Matrix (B.Ax J) (B.Ax J) R

end Blocks

namespace Run

/-- A number of prefix digits at every stage. -/
structure Bits (t : Run) where
  count : ℕ → ℕ
  le : ∀ n, count n ≤ (t.s n).b

def xBits (t : Run) : t.Bits where
  count n := (t.s n).kx
  le n := (t.s n).kx_le.trans (t.s n).ky_lt.le

def yBits (t : Run) : t.Bits where
  count n := (t.s n).ky
  le n := (t.s n).ky_lt.le

def Bits.val {t : Run} (d : t.Bits) : ℝ :=
  limUnder t.u.f fun n => (d.count n : ℝ) / (t.s n).b

end Run

/-- Labels for the high slots. Shifts label the available layouts. -/
structure Reel where
  M : ℕ → Type
  label : ∀ n, M n → AbsGal ℚ
  L : Type
  [existsLayout : Nonempty L]
  shift : L → ℕ → AbsGal ℚ

attribute [instance] Reel.existsLayout

abbrev Reel.Series (ρ : Reel) (A : Type*) := ∀ n, ρ.M n → A

/-- Raw data of a board. `pick d` will be a generalized inverse to
the p-power operator (`jack d`). `yPref` projects onto Y prefix
along a chosen complementary suffix. -/
structure Board (A : Type) [CommRing A] (B : Blocks p) (t : Run) (J : ℕ) (ρ : Reel) where
  R : Type
  [ring : Ring R]
  eval : ρ.Series A →+* R
  plain : Subring R
  pick : t.Bits → R
  yPref : Matrix B.Y B.Y R
  S : Type
  [metric : MetricSpace S]
  [zero : Zero S]
  [cone : CAT0Cone S]
  read : ρ.L → SplitBook (B.Sq J R) S

attribute [instance] Board.ring Board.metric Board.zero Board.cone

variable {A : Type} [CommRing A] {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}

/-- Paste a rectangular block along axis inclusions. -/
def block {I K L R : Type*} [Ring R] [DecidableEq I] [Fintype K] [Fintype L]
    (i : K ↪ I) (j : L ↪ I) (M : Matrix K L R) : Matrix I I R :=
  (1 : Matrix I I R).submatrix id i * M * (1 : Matrix I I R).submatrix j id

/-- Scalar matrix. -/
def diagConst {I R : Type*} [DecidableEq I] [Zero R] (r : R) : Matrix I I R :=
  Matrix.diagonal (fun _ => r)

namespace Board

variable (D : Board A B t J ρ)

def jack (d : t.Bits) : D.R :=
  D.eval fun n _ => (p : A) ^ ((t.s n).b - d.count n)

def pref (d : t.Bits) : D.R :=
  D.jack d * D.pick d

def col {K L : Type*} (M : ρ.Series (Matrix K L A)) : Matrix L K D.R :=
  Matrix.of fun i j => D.eval fun n m => M n m j i

structure Sound : Prop where
  eval_congr {a b} : (∀ᶠ n in t.u.f, a n = b n) → D.eval a = D.eval b
  eval_mem (a : ℕ → A) : D.eval (fun n _ => a n) ∈ D.plain
  pick_mem (d) : D.pick d ∈ D.plain
  jack_pick (d) : D.jack d * D.pick d * D.jack d = D.jack d
  y_mem (i j) : D.yPref i j ∈ D.plain
  pref_y : diagConst (D.pref t.yBits) * D.yPref = D.yPref
  y_pref : D.yPref * diagConst (D.pref t.yBits) = diagConst (D.pref t.yBits)
  pref_rank (l d i) : (D.read l).rk (Matrix.single i i (D.pref d)) = d.val
  static (l l') (M : B.Sq J D.R) : VReg M → (∀ i j, M i j ∈ D.plain) →
    (D.read l).pos M = (D.read l').pos M ∧ (D.read l).neg M = (D.read l').neg M

/-- Tests on static directions: the U plus Y suffix, two negative eyes,
and a positive section in U (defect size specified). -/
inductive Static (t : Run)
  | suffix
  | negPad
  | negY
  | lift (d : t.Bits)

def Static.value {t} (B : Blocks p) : Static t → ℝ
  | .suffix => (B.s : ℝ) + 1 + B.s * (1 - t.yBits.val)
  | .negPad => -((B.s : ℝ) + 1)
  | .negY => 0
  | .lift d => B.s * t.yBits.val + d.val

def pad : B.Sq J D.R :=
  block (B.iu J) (B.iu J) 1

def liftU (d : t.Bits) : Matrix B.U B.U D.R :=
  block B.someU B.someU (diagConst (D.pick t.yBits * D.jack t.yBits)) +
  block B.noneU B.noneU (diagConst (D.pick d * D.jack d))

def staticRay (l : ρ.L) : Static t → D.S
  | .suffix => (D.read l).pos (D.pad + block (B.iy J) (B.iy J) (1 - D.yPref))
  | .negPad => (D.read l).neg D.pad
  | .negY => (D.read l).neg (block (B.iy J) (B.iy J) D.yPref)
  | .lift d => (D.read l).pos (block (B.iu J) (B.iu J) (D.liftU d))

/-- Negative X suffix. -/
def nX (l : ρ.L) : D.S :=
  (D.read l).neg (block (B.ix J) (B.ix J) (diagConst (1 - D.pref t.xBits)))

/-- A graph direction taking coefficients in Y and on axes `z`. -/
def cap {Z : Type} [Fintype Z] (l : ρ.L) (z : Z ↪ B.Ax J)
    (Q : ρ.Series (Matrix B.U B.Y A)) (R : ρ.Series (Matrix B.U Z A)) : D.S :=
  (D.read l).pos
    (D.pad + block (B.iy J) (B.iu J) (D.col Q) + block z (B.iu J) (D.col R))

end Board

open Board

/-- Which axes may be used as Z in Jensen testing. -/
def Allowed {Z : Type} (z : Z ↪ B.Ax J) : Prop :=
  ∀ a, (∀ i, z a ≠ B.iy J i) ∧ (∀ i, z a ≠ B.iu J i)

/-- Jensen comparison from the initial to the center board. The terminal
cap may use *any* coefficients differing from the reply by tiny errors:
the actual comparison uses an intermediate depth, on which these graphs
coincide. -/
def JensenCompare (r : Rules p A) (D E : Board A B t J ρ) (grade : D.S → E.S) : Prop :=
  ∀ {Z : Type} [Fintype Z] (z : Z ↪ B.Ax J) (_ : Allowed z)
    (T C : ℕ → Reply A B Z → Prop), (∀ᶠ n in t.u.f, r.can (t.s n) (T n) (C n)) →
    ∀ x : D.S, ∃ (l l' : ρ.L) (v w : ℕ → Reply A B Z),
      (∀ᶠ n in t.u.f, T n (v n) ∧ C n (w n) ∧ (v n).g = ρ.shift l n) ∧
      ∀ (ε : ℕ → ℝ), Tendsto ε t.u.f (𝓝 0) → ∀ Q R,
        (∀ᶠ n in t.u.f, ∀ m,
          r.Near (t.s n) (ε n) .terminal ((v n).y (ρ.label n m)) (Q n m) ∧
          r.Near (t.s n) (ε n) .terminal ((v n).z (ρ.label n m)) (R n m)) →
        pairing x (D.cap l z Q R) ≤ pairing (grade x)
          (E.cap l' z (fun n m => (w n).y (ρ.label n m)) (fun n m => (w n).z (ρ.label n m)))

structure Board.CenterOK (E : Board A B t J ρ) (r : Rules p A) : Prop where
  tiny {ε} : Tendsto ε t.u.f (𝓝 0) → ∀ a,
    (∀ᶠ n in t.u.f, ∀ m, r.tiny (t.s n) (ε n) .center (a n m)) → E.eval a = 0
  short {ε} : Tendsto ε t.u.f (𝓝 0) → ∀ a,
    (∀ᶠ n in t.u.f, ∀ m, r.short (t.s n) (ε n) (a n m)) → IsUnit (E.eval a)

/-- Archive. The point `x` here is the arithmetic state **including**
the idle shift on pads and Y suffix. So `budget` includes that cost;
`initial` states lower bounds against certain spectator axes. -/
structure Archive (r : Rules p A) (B : Blocks p) (t : Run) (i : Fin B.r) (J : ℕ) where
  reel : Reel
  D : Board A B t J reel
  E : Board A B t J reel
  ds : D.Sound
  es : E.Sound
  centerOK : E.CenterOK r
  grade : D.S → E.S
  jensen : JensenCompare r D E grade
  norm_grade (x) : dist (grade x) 0 ^ 2 ≤ dist x 0 ^ 2
  static_grade (x l a) :
    pairing x (D.staticRay l a) ≤ pairing (grade x) (E.staticRay l a)
  x : D.S
  budget : dist x 0 ^ 2 ≤
    B.r * B.s * (1 - t.xBits.val) + Static.value (t := t) B .suffix
  initial (l a) : Static.value B a ≤ pairing x (D.staticRay l a)
  start (l) (Q : ℕ → Matrix B.U B.Y A) :
    (B.s : ℝ) + 1 - B.s * t.yBits.val ≤
      pairing x (D.cap l (B.ix J) (fun n _ => Q n)
        (fun n m => Q n * r.row i (reel.shift l n * reel.label n m)))
  cancel : (∀ n, (t.s n).kx = (t.s n).ky) →
    ∀ l, coneAdd (grade x) (E.nX l) = E.staticRay l .suffix

def Archived (r : Rules p A) (B : Blocks p) (t : Run) : Prop :=
  ∀ i J, Nonempty (Archive r B t i J)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
