module

public import OAI.NumberTheory.Langlands.GM.Pattern
public import OAI.NumberTheory.Langlands.GM.Torus

/-!
# Matrices of given weight shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


variable {G}
local notation "B" => Matrix J J ℂ

def Shift (w : J → Weight G) (α : Weight G) : B → Prop :=
  Pattern (fun i j => w i - w j = α)

namespace Shift

variable {w : J → Weight G} {α β : Weight G} {X Y : Matrix J J ℂ}

omit [DecidableEq J] in
lemma mul (hx : Shift w α X) (hy : Shift w β Y) : Shift w (α+β) (X*Y) :=
  Pattern.mul hx hy fun _ _ _ h h' => by rw [← h, ← h', sub_add_sub_cancel]

omit [DecidableEq J] in
lemma bracket (hx : Shift w α X) (hy : Shift w β Y) : Shift w (α+β) (X*Y-Y*X) :=
  Pattern.sub (hx.mul hy) (show Shift w (α+β) _ by rw [add_comm]; exact hy.mul hx)

omit [DecidableEq J] [Fintype J] in
lemma adj (hx : Shift w α X) : Shift w (-α) Xᴴ :=
  Pattern.adj hx fun _ _ h => by rw [← h, neg_sub]

lemma nilpotent (hx : Shift w α X) (ha : α ≠ 0) : IsNilpotent X := by
  have hp : Pattern (fun i j => wdot α (w j) < wdot α (w i)) X := by
    refine Pattern.mono hx fun i j h => sub_pos.mp ?_
    rw [← map_sub, h]
    exact wdot_pos ha
  exact hp.nilpotent (fun _ _ _ h h' => lt_trans h' h) (fun _ => lt_irrefl _)

lemma iff_dia : Shift w α X ↔
    ∀ z : Ht G, diagonal (fun i => z (w i)) * X - X * diagonal (fun i => z (w i)) = (z α) • X := by
  constructor
  · intro hx z
    ext i j
    by_cases h : X i j = 0
    · simp [h]
    rw [← hx i j h]
    simp; ring
  · intro h i j he
    refine wt_ext_ht fun z => mul_right_cancel₀ he ?_
    rw [map_sub, sub_mul]; simpa [mul_comm] using congrArg (fun T : B => T i j) (h z)

lemma iff_dHt {X : A} : Shift (eps G) α X ↔
    ∀ z : Ht G, dHt z * X - X * dHt z = z α • X := iff_dia

lemma da {X : A} (hx : Shift (eps G) α X) (s : Shape ι J) :
    Shift (s.grade G) α (s.da X) := by
  refine iff_dia.mpr fun z => ?_
  rw [← s.da_dHt, ← s.da_bracket, iff_dHt.mp hx, s.da_smul]

lemma tor {X : A} (hx : Shift (eps G) α X) (t : Tor G) :
    (torPoint t).val * X * (torPoint t)⁻¹.val = t α • X := by
  rw [← map_inv, val_torPoint, val_torPoint]
  ext i j
  by_cases h : X i j = 0
  · simp [h]
  rw [← hx i j h, t.map_sub_eq_div]
  simp only [mul_diagonal, diagonal_mul, AddChar.inv_apply', Matrix.smul_apply, smul_eq_mul]
  ring
