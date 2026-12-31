module

public import OAI.Tactic.FiniteModel.Low.Word

/-!
# Low-level meaning of a theory

The signature is a family of predicates indexed by naturals; arguments
are passed encoded as a single natural. The pure expressions are SIMD
terms. We keep finite disjunction trees, before expanding to CNF with a
clause per direction.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Low

abbrev Pred (s : Stage) := Nat → s.Slot → Prop
abbrev Model (s : Stage) := Nat → Pred s

structure Lit where
  id : Nat
  neg : Bool
  w : Nat
  arg : Word w

def signed (b : Bool) (p : Prop) := cond b (¬p) p

def Lit.denote {s} (x : Model s) (e : Env) (a : Lit) (i : s.Slot) : Prop :=
  signed a.neg (x a.id (eval e a.arg).toNat i)

inductive Range (w : Nat) where
  | full
  | pair (lo hi : Word w)

def Range.holds (e : Env) {w} (r : Range w) (j : BitVec w) : Prop :=
  match r with
  | .full => True
  | .pair a b => eval e a ≤ j ∧ j < eval e b

inductive D where
  | lit (a : Lit)
  | or (a b : D)
  | guard (g : Word 1) (a : D)
  | loop (w : Nat) (r : Range w) (a : D)

def Env.withIdx (e : Env) (idx : Nat) : Env := { e with idx }

def D.denote {s} (x : Model s) (e : Env) : D → s.Slot → Prop
  | .lit a, i => a.denote x e i
  | .or a b, i => a.denote x e i ∨ b.denote x e i
  | .guard g a, i => eval e g = 1 ∧ a.denote x e i
  | .loop _ r a, i => ∃ j, r.holds e j ∧ a.denote x (e.withIdx j.toNat) i

inductive Face where
  | plain (want : Bool)
  | head (a : Lit)

structure Rule where
  guard : Word 1
  lo : Word 24
  hi : Word 24
  face : Face
  body : D

def Quant {s : Stage} (want : Bool) (p : s.Slot → Prop) :=
  cond want (∃ i, p i) (∀ i, p i)

def Face.ok {s} (x : Model s) (e : Env) (f : Face) (p : s.Slot → Prop) : Prop :=
  match f with
  | .plain b => Quant b p
  | .head a => ∀ i, a.denote x e i ↔ p i

def mainEnv (s : Stage) (arg : Nat) : Env := ⟨s.lot,arg,0⟩

def Rule.Valid {s} (x : Model s) (r : Rule) (arg : Nat) : Prop :=
  let e := mainEnv s arg
  eval e r.guard = 1 →
  s.In (eval e r.lo) (eval e r.hi) →
  r.face.ok x e (r.body.denote x e)

def Rigid {s} (p : Pred s) (g : Word 1) : Prop :=
  ∀ arg, eval (mainEnv s arg) g = 1 → s.Rigid (p arg)

/-- A shallow embedding allows trees built by conjunction. -/
abbrev Theory := (s : Stage) → Model s → Prop

def rigidity (id : Nat) (g : Word 1) : Theory := fun _ x => Rigid (x id) g

def rule (r : Rule) : Theory := fun _ x => ∀ arg, r.Valid x arg

def join (a b : Theory) : Theory := fun s x => a s x ∧ b s x

def Sub (a b : Theory) : Prop := ∀ s x, a s x → b s x

structure Query where
  n : Nat
  lot : Word 32
  ix : Word 24
  keep : Word 1
  body : D

def rowEnv (r : Nat) : Env := ⟨0,r,0⟩

def Query.Valid {s} (x : Model s) (q : Query) (r : Nat) : Prop :=
  let e := rowEnv r
  eval e q.keep = 1 →
  s.lot = eval e q.lot →
  s.ix = eval e q.ix →
  ∀ i, q.body.denote x (mainEnv s r) i

def Claim (t : Theory) (q : Query) : Prop :=
  ∀ s x, t s x → ∀ r < q.n, q.Valid x r

end OAI.Tactic.FiniteModel.Low
