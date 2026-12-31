module

public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow

/-!
# The line of a flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} {d : ℕ}

def roll : ∀ {d : ℕ}, (Fin d → Line X) → Line X
  | 0, _ => .one X
  | _+1, L => (L 0).mul (roll (fun i => L i.succ))

theorem roll_cls (L : Fin d → Line X) : (roll L).cls = ∑ i, (L i).cls := by
  induction d with
  | zero => simp [roll]
  | succ d ih => rw [roll, Line.cls_mul, ih, Fin.sum_univ_succ]

variable {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

def rollFrame : ∀ {d : ℕ} {L : Fin d → Line X},
    (∀ i, (L i).Frame x) → (roll L).Frame x
  | 0, _, _ => .one x
  | _+1, _, e => (e 0).mul (rollFrame (fun i => e i.succ))

variable {L : Fin d → Line X}

theorem rollFrame_map (e : ∀ i, (L i).Frame x) (φ : A ⟶ B) (h : X.map φ x = y) :
    (rollFrame e).map φ h = rollFrame (fun i => (e i).map φ h) := by
  induction d with
  | zero => exact Line.Frame.one_map ..
  | succ d ih => erw [rollFrame, rollFrame, Line.Frame.mul_map, ih]

theorem rollFrame_scale (e : ∀ i, (L i).Frame x) (u : Fin d → Aˣ) :
    rollFrame (fun i => (e i).scale (u i)) = (rollFrame e).scale (∏ i, u i) := by
  induction d with
  | zero => rw [Fin.prod_univ_zero, Line.Frame.scale_one]; rfl
  | succ d ih =>
    rw [rollFrame, rollFrame, ih, Line.Frame.mul_scale, Fin.prod_univ_succ]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
