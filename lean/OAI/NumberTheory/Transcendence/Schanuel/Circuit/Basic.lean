module

public import Mathlib.Logic.Equiv.Basic

/-!
# Circuits: syntax for monoidal spaces and operations

Infrastructure for the Schanuel proof. Registers carry sets of states.
We can combine registers, combine states on registers in parallel, and run
reversible gates on registers. See `GateSystem` (registers) and `Wires` (states).
Tensor-symmetry laws for gates will be separate from the syntax.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v

/-- Registers `A : R` and gates `A ⇝ B`. Merely the signature. -/
class GateSystem (R : Type u) where
  pair : R → R → R
  Gate : R → R → Type
  idG {A} : Gate A A
  invG {A B} : Gate A B → Gate B A
  seq {A B C} : Gate A B → Gate B C → Gate A C
  par {A B C D} : Gate A C → Gate B D → Gate (pair A B) (pair C D)
  swapG {A B} : Gate (pair A B) (pair B A)
  assocG {A B C} : Gate (pair (pair A B) C) (pair A (pair B C))
  unitR : R
  leftG {A} : Gate (pair unitR A) A
  rightG {A} : Gate (pair A unitR) A

export GateSystem (pair Gate idG invG swapG assocG unitR leftG rightG)
attribute [reducible] pair Gate idG invG GateSystem.seq GateSystem.par swapG assocG unitR leftG rightG

scoped infixr:80 " ◇ " => pair
scoped infixr:29 " ⇝ " => Gate
scoped infixr:80 " ⨷ " => GateSystem.par
scoped infixr:70 " ⨟ " => GateSystem.seq

variable {R : Type u} [GateSystem R]

class Wiring (X : R → Type v) where
  run {A B} (g : A ⇝ B) : X A → X B
  pack {A B} : X A → X B → X (A ◇ B)
  vac : X unitR

export Wiring (run pack vac)

scoped infixr:80 " ⊠ " => pack

/-- Laws on pure products of states and the sequential action of gates.
Operations are part of the structure. -/
class Wires (X : R → Type v) extends Wiring X where
  run_id {A} (x : X A) : run idG x = x
  run_inv {A B} (g : A ⇝ B) (x : X A) : run (invG g) (run g x) = x
  run_inv' {A B} (g : A ⇝ B) (x : X B) : run g (run (invG g) x) = x
  run_seq {A B C} (g : A ⇝ B) (h : B ⇝ C) (x : X A) : run (g ⨟ h) x = run h (run g x)
  run_par {A B C D} (g : A ⇝ C) (h : B ⇝ D) (x : X A) (y : X B) :
    run (g ⨷ h) (x ⊠ y) = run g x ⊠ run h y
  run_swap {A B} (x : X A) (y : X B) : run swapG (x ⊠ y) = y ⊠ x
  run_assoc {A B C} (x : X A) (y : X B) (z : X C) :
    run assocG ((x ⊠ y) ⊠ z) = x ⊠ y ⊠ z
  run_left {A} (x : X A) : run leftG (vac ⊠ x) = x
  run_right {A} (x : X A) : run rightG (x ⊠ vac) = x

export Wires (run_id run_inv run_inv' run_seq run_par run_swap run_assoc run_left run_right)
attribute [simp] run_id run_inv run_inv' run_par run_swap run_assoc run_left run_right

section
variable {X : R → Type v} [Wires X] {A B C D : R}

theorem run_injective (g : A ⇝ B) : Function.Injective (run g : X A → X B) :=
  Function.LeftInverse.injective (run_inv g)

@[simp]
theorem run_inv_swap (x : X A) (y : X B) : run (invG swapG) (x ⊠ y) = y ⊠ x := by
  apply run_injective swapG
  simp

@[simp]
theorem run_inv_assoc (x : X A) (y : X B) (z : X C) :
    run (invG assocG) (x ⊠ y ⊠ z) = (x ⊠ y) ⊠ z := by
  apply run_injective assocG
  simp

@[simp]
theorem run_inv_par (g : A ⇝ C) (h : B ⇝ D) (x : X C) (y : X D) :
    run (invG (g ⨷ h)) (x ⊠ y) = run (invG g) x ⊠ run (invG h) y := by
  apply run_injective (g ⨷ h)
  simp

@[simp]
theorem run_inv_left (x : X A) : run (invG leftG) x = (vac ⊠ x) :=
  run_injective leftG (by simp)

@[simp]
theorem run_inv_right (x : X A) : run (invG rightG) x = (x ⊠ vac) :=
  run_injective rightG (by simp)

end

/-!
# Circuit coherence via token semantics

A balance between two approaches to coherence:

* normalizing wiring diagrams generically in any computable symmetric
  monoidal category (nontrivial to make robust, performant and user
  friendly);
* "just run the circuit on input wires", which is often slick for
  rearrangements, but doesn't automatically handle gates whose output wires
  are entangled (a state on a product needn't be a product).

We use token semantics: test on pure products, and split any entangled
intermediate token into pure products **within contexts**. This suffices to
prove coherence by simple symbolic execution. Examples: tests are labels or
vectors, contexts arbitrary functions resp. linear maps.

This file: the semantics (`Token` and `Coherent`),
lemmas to prove coherence and generic gate lemmas. A separate module has
the tactic.
-/

section
/-- Test semantics: a family of context maps for which testing on products suffices. -/
structure Token (X : R → Type v) [Wires X] where
  ctx {A B} : (X A → X B) → Prop
  self (A) : ctx (fun x : X A => x)
  run_ctx {A B C} (g : B ⇝ C) {f : X A → X B} :
    ctx f → ctx (fun a => run g (f a))
  pack_left {A B C} {f : X A → X B} (y : X C) :
    ctx f → ctx (fun a => f a ⊠ y)
  pack_right {A B C} {f : X A → X B} (y : X C) :
    ctx f → ctx (fun a => y ⊠ f a)
  by_pair {A B C} {f g : X (A ◇ B) → X C} :
    ctx f → ctx g → (∀ a b, f (a ⊠ b) = g (a ⊠ b)) → ∀ x, f x = g x
  by_vac {A} {f g : X unitR → X A} :
    ctx f → ctx g → f vac = g vac → ∀ x, f x = g x

class Coherent (R : Type u) [GateSystem R] : Prop where
  ext {A B : R} {g h : A ⇝ B} :
    (∀ X : R → Type, ∀ [Wires X], Token X → ∀ x : X A, run g x = run h x) → g = h

variable {X : R → Type v} [Wires X] {A B C D : R}

/-- Token for plain types with products (modulo bijections). -/
def Token.bySurjective
    (he : ∀ A B, ∀ z : X (A ◇ B), ∃ x y, x ⊠ y = z)
    (he0 : ∀ z : X unitR, z = vac) :
    Token X where
  ctx _ := True
  self _ := ⟨⟩
  run_ctx _ _ _ := ⟨⟩
  pack_left _ _ := ⟨⟩
  pack_right _ _ := ⟨⟩
  by_pair _ _ h x := by obtain ⟨a,b,rfl⟩ := he _ _ x; exact h a b
  by_vac _ _ h x := by rw [he0 x]; exact h

theorem Token.run_only (t : Token X) (g : A ⇝ B) : t.ctx (run g) :=
  t.run_ctx g (t.self A)

/-! ## Gate algebra -/

variable {E F G : R} [Coherent R]

@[simp]
theorem id_seq (g : A ⇝ B) : idG ⨟ g = g :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_id]

@[simp]
theorem seq_id (g : A ⇝ B) : g ⨟ idG = g :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_id]

theorem seq_assoc (g : A ⇝ B) (h : B ⇝ C) (k : C ⇝ D) :
    (g ⨟ h) ⨟ k = g ⨟ h ⨟ k :=
  Coherent.ext fun _ _ _ _ => by simp only [run_seq]

@[simp]
theorem inv_seq_self (g : A ⇝ B) : invG g ⨟ g = idG :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_inv', run_id]

@[simp]
theorem self_seq_inv (g : A ⇝ B) : g ⨟ invG g = idG :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_inv, run_id]

@[simp]
theorem inv_seq_self_cancel (g : A ⇝ B) (h : B ⇝ C) :
    invG g ⨟ g ⨟ h = h := by rw [← seq_assoc, inv_seq_self, id_seq]

@[simp]
theorem self_seq_inv_cancel (g : A ⇝ B) (h : A ⇝ C) :
    g ⨟ invG g ⨟ h = h := by rw [← seq_assoc, self_seq_inv, id_seq]

theorem cancel_seq_left (g : A ⇝ B) {h k : B ⇝ C} (e : g ⨟ h = g ⨟ k) : h = k := by
  rw [← inv_seq_self_cancel g h, e, inv_seq_self_cancel]

theorem cancel_seq_right (g : B ⇝ C) {h k : A ⇝ B} (e : h ⨟ g = k ⨟ g) : h = k := by
  rw [← seq_id h, ← self_seq_inv g, ← seq_assoc, e, seq_assoc, self_seq_inv, seq_id]

@[simp]
theorem invG_id : invG (idG : A ⇝ A) = idG := by
  rw [← seq_id (invG _), inv_seq_self]

@[simp]
theorem invG_invG (g : A ⇝ B) : invG (invG g) = g := by
  apply cancel_seq_left (invG g)
  rw [self_seq_inv, inv_seq_self]

theorem invG_seq (g : A ⇝ B) (h : B ⇝ C) :
    invG (g ⨟ h) = invG h ⨟ invG g := by
  apply cancel_seq_left (g ⨟ h)
  rw [self_seq_inv, seq_assoc, self_seq_inv_cancel, self_seq_inv]

@[simp]
theorem par_id_id : idG ⨷ idG = (idG : A ◇ B ⇝ A ◇ B) :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by simp

theorem par_seq_par (g : A ⇝ B) (g' : D ⇝ E) (h : B ⇝ C) (h' : E ⇝ F) :
    g ⨷ g' ⨟ h ⨷ h' = (g ⨟ h) ⨷ (g' ⨟ h') :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by simp only [run_seq, run_par]

theorem invG_par (g : A ⇝ B) (h : C ⇝ D) :
    invG (g ⨷ h) = invG g ⨷ invG h := by
  apply cancel_seq_left (g ⨷ h)
  rw [self_seq_inv, par_seq_par, self_seq_inv, self_seq_inv, par_id_id]

@[simp]
theorem invG_swap : invG (swapG : A ◇ B ⇝ B ◇ A) = swapG :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by rw [run_inv_swap, run_swap]

@[simp]
theorem swap_seq_swap : (swapG ⨟ swapG : A ◇ B ⇝ A ◇ B) = idG := by
  rw [← invG_swap (A:=A) (B:=B), self_seq_inv]

end

/-! ## Two worlds -/

@[reducible]
instance : GateSystem Type where
  pair := Prod
  Gate := Equiv
  idG := Equiv.refl _
  invG := Equiv.symm
  seq := Equiv.trans
  par := Equiv.prodCongr
  swapG := Equiv.prodComm _ _
  assocG := Equiv.prodAssoc _ _ _
  unitR := Unit
  leftG := Equiv.punitProd _
  rightG := Equiv.prodPUnit _

instance : Coherent Type where
  ext H := by
    let X : Type → Type := id
    let : Wires X := {
      run := Equiv.toFun
      pack := Prod.mk
      vac := ()
      run_id := by intros; rfl
      run_inv := fun g => Equiv.left_inv g
      run_inv' := fun g => Equiv.right_inv g
      run_seq := by intros; rfl
      run_par := by intros; rfl
      run_swap := by intros; rfl
      run_assoc := by intros; rfl
      run_left := by intros; rfl
      run_right := by intros; rfl
    }
    exact Equiv.ext (H X (.bySurjective (fun _ _ z => ⟨z.1,z.2,rfl⟩) fun _ => rfl))

variable {I : Type}

@[reducible]
instance : GateSystem (I → R) where
  pair A B i := A i ◇ B i
  Gate A B := ∀ i, A i ⇝ B i
  idG _ := idG
  invG g i := invG (g i)
  seq g h i := g i ⨟ h i
  par g h i := g i ⨷ h i
  swapG _ := swapG
  assocG _ := assocG
  unitR _ := unitR
  leftG _ := leftG
  rightG _ := rightG

instance [Coherent R] : Coherent (I → R) where
  ext H := by
    funext i
    apply Coherent.ext
    intro X _ t
    let XI (A : I → R) := X (A i)
    let : Wires XI := {
      run := fun g => run (X:=X) (g i)
      pack := pack (X:=X)
      vac := vac (X:=X)
      run_id := run_id (X:=X)
      run_inv := fun g => run_inv (X:=X) (g i)
      run_inv' := fun g => run_inv' (X:=X) (g i)
      run_seq := fun g h => run_seq (X:=X) (g i) (h i)
      run_par := fun g h => run_par (X:=X) (g i) (h i)
      run_swap := run_swap (X:=X)
      run_assoc := run_assoc (X:=X)
      run_left := run_left (X:=X)
      run_right := run_right (X:=X)
    }
    exact H XI {
      ctx := t.ctx
      self := fun A => t.self (A i)
      run_ctx := fun g => t.run_ctx (g i)
      pack_left := t.pack_left
      pack_right := t.pack_right
      by_pair := t.by_pair
      by_vac := t.by_vac
    }

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
