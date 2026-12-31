module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Lines

/-!
# Shear observations

Shared core observations on a dial (one p-adic register per axis).
The low observation reads a sheared tail; high reads a sheared head.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Block



def gate {A B : Alphabet} (e : A ≃ B) : A.Gate B := ⟨e,True.intro⟩

/-- View a letter through an equivalence. -/
def relabel {A B : Alphabet} (e : A ≃ B) : Port B A := (gate e).symm.port

@[simp] lemma get_relabel {A B : Alphabet} (e : A ≃ B) (a : A) :
    (relabel (A:=A) (B:=B) e).get a = e a := rfl

abbrev blank := finiteKit.unit

abbrev bit (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  (ALab.ofFinite (D p m)).lab

namespace Input

variable [PeriodRings] {p : ℕ} [Fact p.Prime] (X : Input p) {m : ℕ}

abbrev V (m : ℕ) := X.Index → D p m

abbrev tail (m : ℕ) := (ALab.ofFinite (X.V m)).lab

abbrev Dial (m : ℕ) := (bit p m).prod (X.tail m)

/-- Replace tail `y` by `y - z v`. -/
def slide (v : X.V m) : Equiv.Perm (X.Dial m) where
  toFun a := (a.1,a.2 - a.1 • v)
  invFun a := (a.1,a.2 + a.1 • v)
  left_inv := fun _ => Prod.ext rfl (sub_add_cancel ..)
  right_inv := fun _ => Prod.ext rfl (add_sub_cancel_right ..)

/-- Replace head `z` by `z + v·y`. -/
def tip (v : X.V m) : Equiv.Perm (X.Dial m) where
  toFun a := (a.1 + v ⬝ᵥ a.2,a.2)
  invFun a := (a.1 - v ⬝ᵥ a.2,a.2)
  left_inv := fun _ => Prod.ext (add_sub_cancel_right ..) rfl
  right_inv := fun _ => Prod.ext (sub_add_cancel ..) rfl

def van (v : X.V m) : Port (X.tail m) (X.Dial m) :=
  (Port.right _ _).trans (relabel (X.slide v))

def cab (v : X.V m) : Port (bit p m) (X.Dial m) :=
  (Port.left _ _).trans (relabel (X.tip v))

lemma van_get (v : X.V m) (a : X.Dial m) :
    (X.van v).get a = a.2 - a.1 • v := rfl

lemma cab_get (v : X.V m) (a : X.Dial m) :
    (X.cab v).get a = a.1 + v ⬝ᵥ a.2 := rfl

lemma van_rec : Receivable
    (ALab.ofFinite (D p m × X.V m)) (ALab.ofFinite (X.V m)) X.van where
  additive v a b := by
    change (a.2 + b.2) - (a.1 + b.1) • v = (a.2 - a.1 • v) + (b.2 - b.1 • v)
    rw [add_smul]; abel
  affine v w a := by
    change (a.2 - a.1 • (v+w)) + (a.2 - a.1 • (0 : X.V m)) =
      (a.2 - a.1 • v) + (a.2 - a.1 • w)
    rw [smul_add,smul_zero]; abel

lemma cab_rec : Receivable
    (ALab.ofFinite (D p m × X.V m)) (ALab.ofFinite (D p m)) X.cab where
  additive v a b := by
    change (a.1+b.1) + v ⬝ᵥ (a.2+b.2) = (a.1 + v ⬝ᵥ a.2) + (b.1 + v ⬝ᵥ b.2)
    rw [dotProduct_add]; abel
  affine v w a := by
    change (a.1+(v+w) ⬝ᵥ a.2) + (a.1+0 ⬝ᵥ a.2) =
      (a.1 + v ⬝ᵥ a.2) + (a.1 + w ⬝ᵥ a.2)
    rw [add_dotProduct,zero_dotProduct]; abel

end Input

lemma card_bit (p : ℕ) [Fact p.Prime] (m : ℕ) : Nat.card (bit p m) = p^m := by
  change Nat.card (ZMod _) = _
  rw [Nat.card_eq_fintype_card,ZMod.card]

lemma card_blank : Nat.card blank = 1 := by
  change Nat.card Unit = 1
  simp

namespace Input

variable [PeriodRings] {p : ℕ} [Fact p.Prime] (X : Input p)

def q : ℕ := X.key.n + 1

lemma axes : Nat.card X.Axis = X.q := Nat.card_fin _

lemma card_tail (m : ℕ) : Nat.card (X.tail m) = (p^m)^X.key.n := by
  change Nat.card (Fin X.key.n → bit p m) = _
  rw [Nat.card_fun,Nat.card_fin,card_bit]

lemma card_dial (m : ℕ) : Nat.card (X.Dial m) = (p^m)^X.q := by
  change Nat.card (bit p m × X.tail m) = _
  rw [Nat.card_prod,card_bit,card_tail,q,pow_succ']

variable {m : ℕ}

/-- Flatten to an array. -/
def flat (m : ℕ) : X.Dial m ≃ (X.Axis → D p m) where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv z := Prod.ext rfl (funext fun i => rfl)
  right_inv x := by funext i; cases i using Fin.cases <;> simp

@[simp] lemma flat_head (z : X.Dial m) : X.flat m z 0 = z.1 := rfl
@[simp] lemma flat_tail (z : X.Dial m) (i : X.Index) : X.flat m z i.succ = z.2 i :=
  rfl

end Input

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
