module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Echo
public import OAI.NumberTheory.Langlands.PagesDefs

/-!
# Three registers and their page
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers

set_option autoImplicit false

variable (k : ℕ) (Y : Type)

abbrev Ω := ZMod k × ZMod k × Y
abbrev Amount := ZMod k × Y → ZMod k

variable {k Y}

def shift (a : Amount k Y) : Equiv.Perm (Ω k Y) where
  toFun w := (w.1 + a w.2, w.2)
  invFun w := (w.1 - a w.2, w.2)
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma shift_apply (a : Amount k Y) (w) : shift a w = (w.1+a w.2,w.2) := rfl

lemma shift_zero : shift (0 : Amount k Y) = 1 := by ext <;> simp

lemma shift_add (a b : Amount k Y) : shift (a + b) = shift a * shift b := by
  ext <;> simp
  rw [add_comm (a _), add_assoc]

section Shear

variable (k) [AddCommGroup Y]

def shear (y : Y) : Equiv.Perm (Ω k Y) where
  toFun w := (w.1,w.2.1,w.2.2 + w.2.1.val • y)
  invFun w := (w.1,w.2.1,w.2.2 - w.2.1.val • y)
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma shear_apply (y : Y) (w) :
    shear k y w = (w.1,w.2.1,w.2.2 + w.2.1.val • y) := rfl

lemma activate (s d : Y) (t : Y → ZMod k) :
    shear k d * shift (amount t (s+d)) = shift (amount t s) * shear k d := by
  ext <;> simp [amount, smul_add]
  apply congrArg t
  rw [add_comm (_ • s), add_assoc]

end Shear

variable (k Y)

def letter : Fin 3 → Type :=
  Fin.cases (motive := fun _ => Type) (ZMod k)
    (Fin.cases (motive := fun _ => Type) (ZMod k) (fun _ => Y))

/-- Register page. Order: x (translated), z (should become audible), y. -/
def page : Page (Ω k Y) (Fin 3) where
  Letter := letter k Y
  enc := {
    toFun := fun w => Fin.cases w.1 (Fin.cases w.2.1 (fun _ => w.2.2))
    invFun := fun f => (f 0, f 1, f 2)
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun i => by fin_cases i <;> rfl
  }

def x : Set (Fin 3) := {0}
def z : Set (Fin 3) := {1}
def xz : Set (Fin 3) := {0,1}

def u : Fin 3 → ℝ := ![1,0,0]
def v : Fin 3 → ℝ := ![0,1,0]

def X := (page k Y).point u
def Z := (page k Y).point v
def J := (page k Y).point (u+v)
def C := (page k Y).point (-v)
def F := (page k Y).point 1

open Real

lemma u_dot [NeZero k] (y : Fin 3 → ℝ) :
    (page k Y).dot u y = log k * y 0 := by
  simp [Page.dot, Page.weight, Fin.sum_univ_succ, u, page, letter,
    Nat.card_eq_fintype_card, ZMod.card]

lemma j_dot [NeZero k] :
    (page k Y).dot (u+v) (u+v) = 2 * log k := by
  simp [Page.dot, Page.weight, Fin.sum_univ_succ, u, v, page, letter,
    Nat.card_eq_fintype_card, ZMod.card, two_mul]

lemma c_dot [NeZero k] :
    (page k Y).dot (-v) (-v) = log k := by
  simp [Page.dot, Page.weight, Fin.sum_univ_succ, v, page, letter,
    Nat.card_eq_fintype_card, ZMod.card]

variable {k Y}

lemma agree (S : Set (Fin 3)) (a b : Ω k Y) :
    ((page k Y).part S).same a b ↔
      (0 ∈ S → a.1 = b.1) ∧ (1 ∈ S → a.2.1 = b.2.1) ∧ (2 ∈ S → a.2.2 = b.2.2) := by
  change ((fun i : S => (page k Y).enc a i) = fun i : S => (page k Y).enc b i) ↔ _
  constructor
  · intro h
    exact ⟨fun e => congrFun h ⟨0,e⟩, fun e => congrFun h ⟨1,e⟩, fun e => congrFun h ⟨2,e⟩⟩
  · rintro ⟨hx,hz,hy⟩
    apply funext
    rintro ⟨i,hi⟩
    fin_cases i
    · exact hx hi
    · exact hz hi
    · exact hy hi

lemma same_x (a b : Ω k Y) :
    ((page k Y).part x).same a b ↔ a.1=b.1 := by simp +decide [agree, x]

lemma same_z (a b : Ω k Y) :
    ((page k Y).part z).same a b ↔ a.2.1=b.2.1 := by simp +decide [agree, z]

lemma same_xz (a b : Ω k Y) :
    ((page k Y).part xz).same a b ↔ a.1=b.1 ∧ a.2.1=b.2.1 := by simp +decide [agree, xz]

lemma same_not_z (a b : Ω k Y) :
    ((page k Y).part zᶜ).same a b ↔ a.1=b.1 ∧ a.2.2=b.2.2 := by simp +decide [agree, z]

/-- New page using as second coordinate x translated by an amount that specifies z. -/
def tilt (Y : Type) (e : Equiv.Perm (ZMod k)) : Equiv.Perm (Ω k Y) where
  toFun w := (w.1, w.1 + e w.2.1, w.2.2)
  invFun w := (w.1,e.symm (-w.1+w.2.1), w.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma tilt_apply (e : Equiv.Perm (ZMod k)) (w : Ω k Y) :
    tilt Y e w = (w.1,w.1 + e w.2.1,w.2.2) := rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers
