module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.EllipticRank.Oscillator.Laminate
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

/-!
# Mask algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Setup

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Classical IPred
set_option synthInstance.maxSize 4096

variable (u : Setup)

@[internal] def shade (p : IPred u.h.I) : u.params.mat :=
  u.params.k.panelMask ★(fun i => p i.1)

@[internal] def pane (i : u.h.I) : u.params.mat :=
  u.shade ★(fun j => j = i)

theorem shade_full : u.shade fullP = 1 := by
  standardize; ext; simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem shade_empty : u.shade emptyP = 0 := by
  standardize; ext; simp [Matrix.diagonal_apply]

theorem shade_plus {p : IPred u.h.I} {i : u.h.I} (hi : i ∉ p) :
    u.shade (plus i p) = u.pane i + u.shade p := by
  standardize with hi
  ext ⟨j,a⟩ b
  by_cases e : j = i <;> simp [Matrix.diagonal_apply,e,hi]

theorem pane_square (i : u.h.I) : u.pane i * u.pane i = u.pane i := by
  standardize
  ext a b
  simp [Matrix.diagonal_apply]
  grind

theorem pane_disj {i j : u.h.I} (h : i ≠ j) : u.pane i * u.pane j = 0 := by
  standardize with h
  ext ⟨a,x⟩ b
  by_cases e : a = i <;> simp [Matrix.diagonal_apply,e]
  grind

@[internal] def liftPerm (p : HPerm u.h.I) : HPerm u.params.L :=
  ★(Equiv.prodCongr p (Equiv.refl _))

@[internal] def swing (p : HPerm u.h.I) : u.params.mat :=
  u.params.k.pm (u.liftPerm p)

@[internal] def swapMat (i j : u.h.I) : u.params.mat :=
  u.swing ★(Equiv.swap i j)

theorem send_gate_swing (g : Gate) :
    u.send (Op.gate g) = u.swing (u.h.move ★(g)) := by
  rw [u.send_gate]
  standardize
  ext ⟨i,a⟩ ⟨j,b⟩
  simp

theorem swing_pane (p : HPerm u.h.I) (i : u.h.I) :
    u.swing p * u.pane i = u.pane (p i) * u.swing p := by
  standardize
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases e : a = p b <;> simp [e]
  split_ifs <;> rfl

theorem swapMat_sq (i j : u.h.I) : u.swapMat i j * u.swapMat i j = 1 := by
  unfold swapMat swing
  rw [← NF.pm_mul]
  convert u.params.k.pm_one (I:=u.params.L) using 2
  standardize
  ext; all_goals simp

theorem swapMat_pane (i j : u.h.I) :
    u.swapMat i j * u.pane i = u.pane j * u.swapMat i j := by
  let p : HPerm u.h.I := ★(Equiv.swap i j)
  have e : p i = j := by unfold p; standardize; simp
  have h := u.swing_pane p i
  rw [e] at h
  unfold swapMat
  exact h

theorem send_gate_pane (g : Gate) (i : u.h.I) :
    u.send (Op.gate g) * u.pane i = u.pane (u.h.move ★(g) i) * u.send (Op.gate g) := by
  rw [u.send_gate_swing, u.swing_pane]

theorem send_pure_pane {A : u.d.R} (h : A.Pure) (i : u.h.I) :
    u.send A * u.pane i = u.pane i * u.send A := by
  rw [u.send_pure h]
  standardize
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases e : a = b <;> simp [e]

end OAI.NumberTheory.ShaFiniteness.Init.Setup
