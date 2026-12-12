module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Shape
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.HodgeVariation

/-!
# Primed expressions

Normal forms for *p-adic Schanuel* §8 (TeX L5444–71, L6240–46).
Also for §§9,10: even for a preparation given as a general
`Seed` we can ask that the **actual seed used** be in
normal form.

* `Seed.Stock`: product of templates with specified factorings.
* `Seed.Primed`: geodesic tree with leaves stock acted on by
  gates (including unacted-on stock points).
* `Seed.Stack`: product of primed expressions.

All products allow permutations, including identifying the
output with a specified register. In particular defining stock by
closure under tensor product and permutation just specifies
(possibly nested) factorings. It doesn't even allow an action by
a non-permutation gate.

`Seed.normalize` distributes permutations, tensor products
and gate actions over segment interpolations; it produces
primed expressions. This uses the `Rope` geodesic-tree
language intermediately; in the product of two trees the
second tree is **grafted** to the first. The leaves are
represented as `Operand` (bare input, gate acting on it).
The product of leaves is just the product of those pairs.
Permuting a leaf means permuting the input and conjugating
the gate by precisely that permutation. Applying a gate means
appending to the leaf gate.

In particular this retains design features such as a mode
factor starting as an origin: along each choice of interpoland
at the segment nodes, the resulting stock point is built up by
just the original tensors and permutations. And the construction
is purely uniform in all the data: the only extra labels or
permutations in gates are identities and those from the expression
itself; no new choices depending e.g. on the scale or amplitude
or sample are needed. See the definitions here and also the
`Shape` invariant.

Correctness (including evaluation, preservation of format,
and depth bound) in `Normalization`, not here.

Credits as in `Syntax`, `Shape`, `Rope`. Related:
`PeriodBounds.Tail.SeedTree`, a similar rope method directly targeting
a stricter grammar with mode factors and special transports
in *Arithmetic estimates* §11. Here normalizing from general seed syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Seed

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {G : Reg ι → Type*} {F : Reg ι → Type*}

/-- Product of templates. -/
inductive Stock : {X : Reg ι} → Seed G X → Prop
  | O (X) : Stock (.O X)
  | ghz (X b t) : Stock (.ghz X b t)
  | flag (X add b t) : Stock (.flag X add b t)
  | tensor {X Y} {x : Seed G X} {y : Seed G Y} :
      Stock x → Stock y → Stock (x.tensor y)
  | perm {X Y : Reg ι} {x : Seed G X} (e : ∀ i, X i ≃ Y i) :
      Stock x → Stock (x.perm e)

/-- Geodesic expression on gated products of templates. -/
inductive Primed : {X : Reg ι} → Seed G X → Prop
  | bare {X} {x : Seed G X} : Stock x → Primed x
  | gate {X} {x : Seed G X} (s : Script G X) : Stock x → Primed (x.gate s)
  | seg {X} {x y : Seed G X} (u) : Primed x → Primed y → Primed (.seg u x y)

/-- Product of primed seed expressions. -/
inductive Stack : {X : Reg ι} → Seed G X → Prop
  | primed {X} {x : Seed G X} : Primed x → Stack x
  | tensor {X Y} {x : Seed G X} {y : Seed G Y} :
      Stack x → Stack y → Stack (x.tensor y)
  | perm {X Y : Reg ι} {x : Seed G X} (e : ∀ i, X i ≃ Y i) :
      Stack x → Stack (x.perm e)

variable {X : Reg ι} {x : Seed G X}

lemma Stock.map (h : x.Stock) (f : ∀ X, G X → F X) :
    (x.map f).Stock := by
  induction h with
  | O => exact .O _
  | ghz => exact .ghz ..
  | flag => exact .flag ..
  | tensor _ _ i j => exact .tensor i j
  | perm e _ i => exact .perm e i

lemma Primed.map (h : x.Primed) (f : ∀ X, G X → F X) :
    (x.map f).Primed := by
  induction h with
  | bare h => exact .bare (h.map _)
  | gate _ h => exact .gate _ (h.map _)
  | seg u _ _ i j => exact .seg u i j

lemma Stack.map (h : x.Stack) (f : ∀ X, G X → F X) :
    (x.map f).Stack := by
  induction h with
  | primed h => exact .primed (h.map _)
  | tensor _ _ i j => exact .tensor i j
  | perm e _ i => exact .perm e i

lemma Stock.clamp (h : x.Stock) (B : ℝ) :
    (x.clamp B).Stock := by
  induction h with
  | O => exact .O _
  | ghz => exact .ghz ..
  | flag => exact .flag ..
  | tensor _ _ i j => exact .tensor i j
  | perm e _ i => exact .perm e i

lemma Primed.clamp (h : x.Primed) (B : ℝ) :
    (x.clamp B).Primed := by
  induction h with
  | bare h => exact .bare (h.clamp _)
  | gate _ h => exact .gate _ (h.clamp _)
  | seg u _ _ i j => exact .seg u i j

lemma Stack.clamp (h : x.Stack) (B : ℝ) :
    (x.clamp B).Stack := by
  induction h with
  | primed h => exact .primed (h.clamp _)
  | tensor _ _ i j => exact .tensor i j
  | perm e _ i => exact .perm e i

/-! ## Normalization -/

namespace PrimeAux

def place (x : Seed G X) : Operand G G X := ⟨x, .ident X⟩

def append (s : Script G X) (a : Operand G G X) : Operand G G X :=
  ⟨a.seed, a.finalGate.seq s⟩

def tree : {X : Reg ι} → Seed G X → Rope ι (Operand G G X)
  | _, .O X => .leaf (place (.O X))
  | _, .ghz X b t => .leaf (place (.ghz X b t))
  | _, .flag X add b t => .leaf (place (.flag X add b t))
  | _, .seg u x y => .seg u (tree x) (tree y)
  | _, .tensor x y => (tree x).bi Operand.tensor (tree y)
  | _, .perm e x => (tree x).map (Operand.perm e)
  | _, .gate s x => (tree x).map (append s)

def spell : Rope ι (Operand G G X) → Seed G X
  | .leaf a => .gate a.finalGate a.seed
  | .seg u x y => .seg u (spell x) (spell y)

end PrimeAux

/-- Distribute over segment nodes to obtain a `Primed` seed. -/
def normalize (x : Seed G X) : Seed G X :=
  PrimeAux.spell (PrimeAux.tree x)

/-- Bound for depth after normalization, given initial depth ≤ n. -/
def primeBound (n : ℕ) := 2 ^ n + n + 1

namespace Shape

namespace PrimeAux

abbrev Leaf := Shape × Script.Shape

def leafTensor (a b : Leaf) : Leaf := (a.1.tensor b.1, a.2.tensor b.2)
def leafPerm (a : Leaf) : Leaf := (a.1.perm, a.2.reindex)
def leafGate (s : Script.Shape) (a : Leaf) : Leaf := (a.1, a.2.seq s)

def tree : Shape → Rope Unit Leaf
  | .O => .leaf (.O, .perm)
  | .ghz b t => .leaf (.ghz b t, .perm)
  | .flag b t => .leaf (.flag b t, .perm)
  | .seg u x y => .seg (fun _ => u) (tree x) (tree y)
  | .tensor x y => (tree x).bi leafTensor (tree y)
  | .perm x => (tree x).map leafPerm
  | .gate s x => (tree x).map (leafGate s)

def spell : Rope Unit Leaf → Shape
  | .leaf a => .gate a.2 a.1
  | .seg u x y => .seg (u ()) (spell x) (spell y)

end PrimeAux

/-- Shape of normalization (fractions and scaled temperatures included). -/
def normalize (x : Shape) : Shape :=
  Shape.PrimeAux.spell (Shape.PrimeAux.tree x)

end Shape

end OAI.NumberTheory.Transcendence.VolumeComparison.Seed
