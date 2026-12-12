module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# A logic for polynomial time

Use `CanPT` to assert polynomial-time solvability.
Everything needed to interpret this logic is in this file. In short:
tree words; total polynomial-time functions using a bounded iteration scheme;
higher-order realizers via plots.

Closely modeled on the effectiveness logic (OAI.NumberTheory.Transcendence.Eff.Core; binder
syntax adapted from there), but **different** semantics! See also our
theorems bridging to ordinary computation (Mathlib Turing machines).

## Reading

* A word-shaped task specifies which words would be correct solutions.
  E.g. `Get x` asks for x (according to a representation). Check the
  encoding. E.g., functions (hence also matrices) encoded by full tables!
* `A ⟶ₚ B` asks to solve B given a solution to A.
* `ALLP i, A i` asks to solve uniformly (not giving the index!).
* `INPUTP x, A x` expands to `ALLP x, Get x ⟶ₚ A x`.
* `SOMEP i, A i` asks to solve at least one. `Ensure p A` requires both
  solving A and p true.
* `FINDP x, p x` expands to `SOMEP x, Ensure (p x) (Get x)`.
* `A ∧ₚ B` asks to solve both.
* `Static x` — return x, with **bounded** (as input varies) number of
  results, as in selecting from a fixed menu. So can branch completely
  on its value; preprocess. `StaticHigh` in one higher universe.
* `Little n` asks to return an upper bound in unary. Often, ballpark:
  n polynomial. `Fixed n` asks for static upper bound.

Thus e.g.:
```
CanPT (INPUTP x, ALLP _ : promise x, FINDP y, spec x y)
```
means exactly: ∃ poly-time function from words to words; given any encoding
of a valid x returns an encoding of some y satisfying the spec.

Keep uniformity straight: `∀ x, CanPT ...` outside means may choose an
entire program nonuniformly based on x.

## Semantics

Task indexed by a shape specifying a type of realizers (words, static
values, pairs, functions). Plot = family of realizers parameterized by
input words (uniform poly-time; defined by recursion on shape).
A fixed realizer counts as poly-time if it's a constant plot.

**Meaning of any claim** `CanPT A`: the solution set contains a fixed
such realizer. Work out its behavior on **any plots**, e.g. if it maps
words to words, apply it to the identity plot to see it really is a
polynomial-time algorithm.

Promises OK. The plot property doesn't know about tasks. Output on wrong
inputs needn't be correct, but algorithm still runs in polynomial time.

No trust in tactics, soundness rules, or informal complexity analysis
required (kernel checks proofs).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v

/-- Tree word. One bit per constructor. -/
inductive PWord
| nil
| pair : PWord → PWord → PWord
deriving Inhabited, DecidableEq

namespace PWord

def bits : PWord → List Bool
| nil => [false]
| pair x y => true :: (x.bits ++ y.bits)

def size : PWord → ℕ
| nil => 1
| pair x y => x.size + y.size + 1

def left : PWord → PWord
| nil => nil
| pair x _ => x

def right : PWord → PWord
| nil => nil
| pair _ y => y

def unary : ℕ → PWord
| 0 => nil
| n+1 => pair nil (unary n)

def len : PWord → ℕ
| nil => 0
| pair _ y => y.len + 1

def ofList (l : List PWord) : PWord := l.foldr pair nil

end PWord

/-- Total polynomial time via bounded iteration, à la Cobham. -/
inductive Quick : (PWord → PWord) → Prop
| const (a) : Quick (fun _ => a)
| identity : Quick id
| left : Quick PWord.left
| right : Quick PWord.right
| size : Quick (fun x => .unary x.size)
| len : Quick (fun x => .unary x.len)
| comp {f g} : Quick f → Quick g → Quick (f ∘ g)
| pair {f g} : Quick f → Quick g → Quick (fun x => .pair (f x) (g x))
| cond {b f g} : Quick b → Quick f → Quick g → Quick (fun x => if b x = .nil then f x else g x)
| iter {n f g} : Quick n → Quick f → Quick g →
    (∃ d : ℕ, ∀ x : PWord, ∀ i ≤ (n x).len, (f^[i] (g x)).size ≤ (2+x.size)^d) →
    Quick (fun x => f^[(n x).len] (g x))

/-- Shape of solutions. -/
inductive Shape
| word
| frozen
| both (s t : Shape)
| arr (s t : Shape)

scoped notation "wₚ" => Shape.word
scoped notation "sₚ" => Shape.frozen
scoped infixr:35 " ⊗ₚ " => Shape.both
scoped infixr:25 " ⇒ₚ " => Shape.arr

variable {s t : Shape}

structure Key where
  (α : Type 1)
  (val : α)

/-- The type of realizers. -/
def R : Shape → Type 2 :=
  Shape.rec
    (ULift PWord) Key
    (fun _ _ a b => a × b)
    (fun _ _ a b => a → b)

def Plot : (s : Shape) → (PWord → R s) → Prop :=
  Shape.rec
    (fun f => Quick (fun i => ULift.down (f i)))
    (fun f => (Set.range f).Finite ∧
      ∀ g : Key → PWord, Quick (fun i => g (f i)))
    (fun _ _ a b f => a (fun i => (f i).1) ∧ b (fun i => (f i).2))
    (fun _ _ a b f => ∀ r : PWord → PWord, Quick r →
      ∀ x, a x → b (fun i => (show _ → _ from f (r i)) (x i)))

structure PTask (s : Shape) where
  solves : R s → Prop

def CanPT (A : PTask s) : Prop :=
  ∃ r, Plot s (fun _ => r) ∧ A.solves r

def PTask.arr (A : PTask s) (B : PTask t) : PTask (s ⇒ₚ t) :=
  ⟨fun f => ∀ x, A.solves x → B.solves ((show R s → R t from f) x)⟩

def PTask.both (A : PTask s) (B : PTask t) : PTask (s ⊗ₚ t) :=
  ⟨fun r => A.solves r.1 ∧ B.solves r.2⟩

scoped infixr:25 " ⟶ₚ " => PTask.arr
scoped infixr:35 " ∧ₚ " => PTask.both

def Ensure (p : Prop) (A : PTask s) : PTask s := ⟨fun r => p ∧ A.solves r⟩

class PRep (α : Sort u) where
  encode : α → PTask wₚ

section

variable {α : Sort u}

def AllP (A : α → PTask s) : PTask s := ⟨fun r => ∀ x, (A x).solves r⟩
def SomeP (A : α → PTask s) : PTask s := ⟨fun r => ∃ x, (A x).solves r⟩

def Get [PRep α] (x : α) : PTask wₚ := PRep.encode x

def InputP [PRep α] (A : α → PTask s) : PTask (wₚ ⇒ₚ s) :=
  AllP fun x => Get x ⟶ₚ A x

def FindP [PRep α] (p : α → Prop) : PTask wₚ :=
  SomeP fun x => Ensure (p x) (Get x)

def IdleP : PTask wₚ := ⟨fun _ => True⟩

end

def StaticHigh {α : Type 1} (x : α) : PTask sₚ :=
  ⟨fun r => r = (⟨α, x⟩ : Key)⟩

def Static {α : Type} (x : α) : PTask sₚ :=
  StaticHigh (ULift.up x : ULift.{1} α)

/-! Like for ∃, the binder types below can be duplicated by lean:
avoid capture! e.g. don't write `(x y : T x)`. -/

section
open Lean

syntax ebPlain := "(" binderIdent+ " : " term ")"
syntax ebInst := "[" (atomic(ident " : "))? term "]"
syntax ebBracketed := ebPlain <|> ebInst
syntax ebMany := ebBracketed+
syntax ebOne := binderIdent+ (" : " term)?
syntax ebinders := ebOne <|> ebMany

meta def expandEBinders (combinator : Name) (bs : Syntax) (body : Syntax) : MacroM Syntax := do
  let op := mkCIdentFrom (← getRef) combinator
  if bs[0].getKind == ``ebOne then
    let b := bs[0]
    expandExplicitBindersAux op b[0].getArgs (if b[1].isNone then none else some b[1][1]) body
  else
    bs[0][0].getArgs.foldrM (fun b tail => do
      if b[0].getKind == ``ebInst then
        if b[0][1].isNone then
          return (← `($op (fun [$(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
        else
          return (← `($op (fun [$(⟨b[0][1][0]⟩) : $(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
      else
        expandExplicitBindersAux op b[0][1].getArgs (some b[0][3]) tail)
      body

scoped macro "ALLP " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``AllP bs A⟩

scoped macro "SOMEP " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``SomeP bs A⟩

scoped macro "INPUTP " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``InputP bs A⟩

scoped macro "FINDP " x:ident ", " p:term : term =>
  `(FindP fun $x:ident => $p)

scoped macro "FINDP " x:ident " : " ty:term ", " p:term : term =>
  `(FindP fun $x:ident : $ty => $p)

end

/-! ### Standard representations -/

def PTask.accepts (A : PTask wₚ) (w : PWord) : Prop := A.solves (ULift.up w)

def CodeP {α : Sort u} [PRep α] (x : α) (w : PWord) : Prop := (Get x).accepts w

def TaskOf (p : PWord → Prop) : PTask wₚ := ⟨fun r => p (ULift.down r)⟩

instance repWord : PRep PWord := ⟨fun w => TaskOf (· = w)⟩

/-- Give two words, paired. -/
def PackP (A B : PTask wₚ) : PTask wₚ :=
  TaskOf fun w => ∃ a b, A.accepts a ∧ B.accepts b ∧ w = .pair a b

scoped infixr:36 " ⋏ₚ " => PackP

instance repNat : PRep ℕ := ⟨fun n => Get (PWord.unary n)⟩

instance repFin (n : ℕ) : PRep (Fin n) := ⟨fun i => Get i.val⟩

def Little (n : ℕ) : PTask wₚ := FINDP m : ℕ, n ≤ m

def Fixed (n : ℕ) : PTask sₚ := SOMEP m : ℕ, Ensure (n ≤ m) (Static m)

instance repBool : PRep Bool := ⟨fun b => Get b.toNat⟩

instance repProp : PRep Prop := ⟨fun p => Get (@decide p (Classical.propDecidable _))⟩

instance repProof (p : Prop) : PRep p := ⟨fun _ => Get PWord.nil⟩
instance repUnit : PRep PUnit.{u+1} := ⟨fun _ => Get PWord.nil⟩

instance repSubtype {α : Type u} [PRep α] (p : α → Prop) : PRep (Subtype p) :=
  ⟨fun x => Get x.val⟩

instance repULift {α : Type u} [PRep α] : PRep (ULift.{v} α) := ⟨fun x => Get x.down⟩

instance repProd {α : Type u} {β : Type v} [PRep α] [PRep β] : PRep (α × β) :=
  ⟨fun x => Get x.1 ⋏ₚ Get x.2⟩

instance repSigma {α : Type u} {β : α → Type v} [PRep α] [∀ a, PRep (β a)] : PRep (Sigma β) :=
  ⟨fun x => Get x.1 ⋏ₚ Get x.2⟩

instance repSum {α : Type u} {β : Type v} [PRep α] [PRep β] : PRep (α ⊕ β) :=
  ⟨fun
    | .inl a => Get false ⋏ₚ Get a
    | .inr b => Get true ⋏ₚ Get b⟩

instance repOption {α : Type u} [PRep α] : PRep (Option α) :=
  ⟨fun
    | none => Get PWord.nil
    | some a => Get PWord.nil ⋏ₚ Get a⟩

def PackListP (Ts : List (PTask wₚ)) : PTask wₚ :=
  Ts.foldr PackP (Get PWord.nil)

instance repList {α : Type u} [PRep α] : PRep (List α) :=
  ⟨fun xs => PackListP (xs.map Get)⟩

instance repMultiset {α : Type u} [PRep α] : PRep (Multiset α) :=
  ⟨fun m => FINDP xs : List α, (xs : Multiset α) = m⟩

instance repFinset {α : Type u} [PRep α] : PRep (Finset α) :=
  ⟨fun s => Get s.val⟩

def IsEnumP {α : Type u} (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs

def EnumP (α : Type u) [PRep α] : PTask wₚ :=
  FINDP xs : List α, IsEnumP xs

/-- Function value table; domain values in any order, each once. -/
instance repTable {α : Type u} {β : α → Type v} [PRep α] [∀ x, PRep (β x)] :
    PRep (∀ x, β x) :=
  ⟨fun f => SOMEP xs : List α, Ensure (IsEnumP xs)
    (Get (xs.map (fun x => (⟨x, f x⟩ : Sigma β))))⟩

instance repMatrix {α β γ : Type*} [PRep α] [PRep β] [PRep γ] : PRep (Matrix α β γ) :=
  inferInstanceAs (PRep (α → β → γ))

def EqP (α : Sort u) [PRep α] : PTask (wₚ ⇒ₚ wₚ ⇒ₚ wₚ) :=
  INPUTP x y : α, Get (x = y)

def Bits (n : ℕ) : PTask wₚ := Get n.bits

instance repInt : PRep ℤ := ⟨fun n => Get (n < 0) ⋏ₚ Bits n.natAbs⟩
instance repRat : PRep ℚ := ⟨fun q => Get q.num ⋏ₚ Bits q.den⟩

def zrepr : (n : ℕ) → ZMod n → ℤ
| 0 => id
| _ + 1 => fun x => (x.val : ℤ)

instance repZMod (n : ℕ) : PRep (ZMod n) :=
  ⟨fun x => Get (zrepr n x)⟩

def ShortTask (A : PTask wₚ) : PTask wₚ :=
  ALLP w, ALLP _ : A.accepts w, Little w.size

/-- Bound code sizes by a polynomial. -/
def ShortP {α : Sort u} [PRep α] (x : α) : PTask wₚ :=
  ShortTask (Get x)

/-- May encode x in many ways but if some given can bound length of
all encodings polynomially. -/
def CompactP (α : Sort u) [PRep α] : PTask (wₚ ⇒ₚ wₚ) :=
  INPUTP x : α, ShortP x

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
