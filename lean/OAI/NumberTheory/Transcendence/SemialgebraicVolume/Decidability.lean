module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Computability.Partrec

/-!
# First-order sentences about semialgebraic volumes

A volume relation specifies the ordered-field formula defining each fiber.
We encode the syntax by pairing natural numbers and formulate decidability
of the resulting first-order theory.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume

/-! ## Syntax -/

/-- Ring terms. Argument `n` counts variables in scope. -/
inductive Term (n : ℕ)
  | var (i : Fin n)
  | zero
  | one
  | neg (t : Term n)
  | add (t u : Term n)
  | mul (t u : Term n)

/-- First-order formulas in an expansion by relation symbols
`L k` of arity `k`. Argument `n` counts variables in scope
(including those bound by surrounding quantifiers);
de Bruijn indices, innermost 0. Primitives ⊥, ¬, ∧, ∃ suffice. -/
inductive Fml (L : ℕ → Type) : ℕ → Type
  | eq {n : ℕ} (t u : Term n) : Fml L n
  | lt {n : ℕ} (t u : Term n) : Fml L n
  | rel {n k : ℕ} (r : L k) (ts : Fin k → Term n) : Fml L n
  | bot {n : ℕ} : Fml L n
  | not {n : ℕ} (φ : Fml L n) : Fml L n
  | and {n : ℕ} (φ ψ : Fml L n) : Fml L n
  | ex {n : ℕ} (φ : Fml L (n + 1)) : Fml L n

/-- No extra symbols (ordered-field language). -/
def FLang (_ : ℕ) := Empty

/-- Volume symbols. The arity is `p + 1` for `p` parameters; the **last**
argument is the proposed volume. Dimension `d` may be zero. The set
whose volume we take is specified by an arbitrary formula `φ` in
the ordered-field language; its free variables are the parameters
followed by the coordinates. -/
inductive VLang : ℕ → Type
  | of (p d : ℕ) (φ : Fml FLang (p + d)) : VLang (p + 1)

variable {R : Type} {L : ℕ → Type} {n : ℕ}

/-- Quantifier-free. -/
def Fml.QF : Fml L n → Prop
  | .eq .. | .lt .. | .rel .. | .bot => True
  | .not φ => φ.QF
  | .and φ ψ => φ.QF ∧ ψ.QF
  | .ex _ => False

/-! ## Semantics -/

/-- Interpretation of the extra symbols. -/
abbrev Interp (L : ℕ → Type) (R : Type) :=
  ∀ k, L k → (Fin k → R) → Prop

def Term.eval [Ring R] : Term n → (Fin n → R) → R
  | .var i, x => x i
  | .zero, _ => 0
  | .one, _ => 1
  | .neg t, x => -t.eval x
  | .add t u, x => t.eval x + u.eval x
  | .mul t u, x => t.eval x * u.eval x

def Fml.eval [Ring R] [LT R] (I : Interp L R) {n : ℕ} : Fml L n → (Fin n → R) → Prop
  | .eq t u, x => t.eval x = u.eval x
  | .lt t u, x => t.eval x < u.eval x
  | .rel r ts, x => I _ r (fun i => (ts i).eval x)
  | .bot, _ => False
  | .not φ, x => ¬ Fml.eval I φ x
  | .and φ ψ, x => Fml.eval I φ x ∧ Fml.eval I ψ x
  | .ex φ, x => ∃ y : R, Fml.eval I φ (Fin.cons y x)

def fieldInterp (R : Type) : Interp FLang R :=
  fun _ r => Empty.elim r

def Fml.feval [Ring R] [LT R] (φ : Fml FLang n) : (Fin n → R) → Prop :=
  φ.eval (fieldInterp R)

open MeasureTheory in
/-- The actual real interpretation. The atom holds iff the Lebesgue
volume equals the proposed (finite, necessarily nonnegative) value. -/
def volInterp : Interp VLang ℝ
  | _, .of p d φ, x =>
    0 ≤ x (Fin.last p) ∧
    volume {z : Fin d → ℝ | φ.feval (Fin.append (fun i => x i.castSucc) z)}
      = ENNReal.ofReal (x (Fin.last p))

def Fml.veval (φ : Fml VLang n) : (Fin n → ℝ) → Prop :=
  φ.eval volInterp

/-! ## Concrete codes -/

/-- Tag with two fields; padded by 0. -/
def pack (tag u v : ℕ) := Nat.pair tag (Nat.pair u v) + 1

/-- A vector encoded by nested pairs ending in 0. -/
def packFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, v => Nat.pair (v 0) (packFin n (fun i => v i.succ))

def Term.encode : Term n → ℕ
  | .var i => pack 0 i 0
  | .zero => pack 1 0 0
  | .one => pack 2 0 0
  | .neg t => pack 3 (Term.encode t) 0
  | .add t u => pack 4 (Term.encode t) (Term.encode u)
  | .mul t u => pack 5 (Term.encode t) (Term.encode u)

def Fml.encode (e : ∀ k, L k → ℕ) {n : ℕ} : Fml L n → ℕ
  | .eq t u => pack 0 t.encode u.encode
  | .lt t u => pack 1 t.encode u.encode
  | .rel (k := k) r ts =>
      pack 2 (Nat.pair k (e k r)) (packFin k fun i => (ts i).encode)
  | .bot => pack 3 0 0
  | .not φ => pack 4 (Fml.encode e φ) 0
  | .and φ ψ => pack 5 (Fml.encode e φ) (Fml.encode e ψ)
  | .ex φ => pack 6 (Fml.encode e φ) 0

def FLang.encode (k) (r : FLang k) : ℕ := Empty.elim r
def Fml.fencode : Fml FLang n → ℕ := Fml.encode FLang.encode

def VLang.encode : ∀ k, VLang k → ℕ
  | _, .of _ d φ => Nat.pair d φ.fencode
def Fml.vencode : Fml VLang n → ℕ := Fml.encode VLang.encode

/-! ## Statement -/

/-- The first-order theory is decidable. A total computable procedure
gives the truth value of any sentence from its code,
and returns false on invalid codes. -/
def DecidableTheory : Prop :=
  ∃ decideTheory : ℕ → Bool, Computable decideTheory ∧
    (∀ φ : Fml VLang 0, decideTheory φ.vencode = true ↔ φ.veval Fin.elim0) ∧
    ∀ n, decideTheory n = true → ∃ φ : Fml VLang 0, φ.vencode = n

end OAI.NumberTheory.Transcendence.SemialgebraicVolume
