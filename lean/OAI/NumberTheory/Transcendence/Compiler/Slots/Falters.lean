module

public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec
import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Falters: utility API

Approximate defeat of a sensor gate. Free moves and precision costs;
losses are natural logs. Also reshuffling a double stack as a stack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Compiler Tensor.Sensor MatrixApprox
open Fintype (card)

variable {l c t r t' r' P P' d : ℝ} {g : Game l c}
    {A W C B A' W' C' B' : Type} {F : Type}

section
variable [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  [NormedField F] [CharZero F]
  {T U : Matrix (C × B) (A × W) F}

theorem Tensor.Sensor.Game.lost.falters (h : g.lost t r T) (P : ℝ) :
    Slots.Falters g t r P T :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

namespace Compiler.Slots.Falters

theorem mono (h : Falters g t r P T) (ht : t' ≤ t) (hr : r' ≤ r) (hp : P' ≤ P) :
    Falters g t' r' P' T := by
  obtain ⟨_, hL, hE⟩ := h
  exact ⟨_, hL.mono ht hr, hE.mono (neg_le_neg hp)⟩

theorem submatrix (h : Falters g t r P T)
    (s : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    Falters g t r P (T.submatrix (Prod.map s b) (Prod.map a w)) := by
  obtain ⟨_, hL, hE⟩ := h
  exact ⟨_, hL.submatrix s b a w, hE.submatrix (Prod.map s b) (Prod.map a w)⟩

theorem warp (h : Falters g t r P T)
    {L : Matrix C' C F} {R : Matrix A A' F} {a b : ℝ}
    (hL : MatSmall a L) (hR : MatSmall b R)
    (hp : P' + a + b + Real.log (card C) + Real.log (card A) ≤ P) :
    Falters g t r P' (warp L R T) := by
  obtain ⟨_, hT, hE⟩ := h
  refine ⟨_, hT.warp L R, ?_⟩
  rw [← warp_sub]
  exact (hE.warp hL hR).mono (by linarith)

theorem map (h : Falters g t r P T) {F' : Type} [NormedField F'] [CharZero F']
    (f : F →+* F') (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Falters g t r P (T.map f) := by
  obtain ⟨_, hL, hE⟩ := h
  refine ⟨_, hL.map f, fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub, hf]
  exact hE i j

theorem via_rank (h : Falters g t r P T)
    (hE : LowRank d (U - T)) (hr : r' + d ≤ r) :
    Falters g t r' P U := by
  obtain ⟨V, hL, hS⟩ := h
  exact ⟨_, hL.add_rank hE hr, by rw [show U - (V + (U-T)) = T - V by abel]; exact hS⟩

theorem via_near (h : Falters g t r P T) {Q : ℝ}
    (hE : Near d (-Q) U T) (hr : r' + d ≤ r)
    (hp : P' + 1 ≤ P) (hq : P' + 1 ≤ Q) :
    Falters g t r' P' U := by
  obtain ⟨_, hL, hS⟩ := h
  refine hL.near ((hE.trans hS.near).mono le_rfl ?_) (by simpa only [add_zero] using hr)
  apply add_le_of_le_sub_right
  exact max_le (by linarith) (by linarith)

end Compiler.Slots.Falters
end

/-! ## Associating copy indices -/

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (T : X → Y → Matrix (C × B) (A × W) F)

theorem Compiler.stack_assoc [Zero F] :
    stack (Function.uncurry T) = (stack fun x => stack (T x)).submatrix
      (Prod.map (Equiv.prodAssoc ..) id) (Prod.map (Equiv.prodAssoc ..) id) := by
  ext ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩
  simp [stack_apply, ite_and]

theorem Compiler.stack_assoc' [Zero F] :
    (stack fun x => stack (T x)) = (stack (Function.uncurry T)).submatrix
      (Prod.map (Equiv.prodAssoc ..).symm id) (Prod.map (Equiv.prodAssoc ..).symm id) := by
  rw [stack_assoc]
  rfl

variable [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype X] [Fintype Y]

theorem Tensor.Sensor.Game.lost.stack_assoc [Field F] [CharZero F] :
    g.lost t r (stack (Function.uncurry T)) ↔ g.lost t r (stack fun x => stack (T x)) :=
  ⟨fun h => by rw [Compiler.stack_assoc']; exact h.submatrix ..,
   fun h => by rw [Compiler.stack_assoc]; exact h.submatrix ..⟩

namespace Compiler.Slots
theorem Falters.stack_assoc [NormedField F] [CharZero F] :
    Falters g t r P (stack (Function.uncurry T)) ↔
      Falters g t r P (stack fun x => stack (T x)) :=
  ⟨fun h => by rw [Compiler.stack_assoc']; exact h.submatrix ..,
   fun h => by rw [Compiler.stack_assoc]; exact h.submatrix ..⟩

end Compiler.Slots

end OAI.NumberTheory.Transcendence
