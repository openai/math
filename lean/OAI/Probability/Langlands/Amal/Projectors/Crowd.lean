module

public import OAI.Probability.Langlands.Amal.Projectors.Tap
public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.CategoryTheory.Langlands.BatteryPack
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Port.TensorLaws

/-!
# Packing API for pairs/triples
-/

@[expose] public section

namespace OAI.Probability.Langlands.Amal.Projectors

open CategoryTheory.Langlands NumberTheory.Langlands
open scoped Ac
open Port

variable {A : Ac.{0}} [Tensor A] {W X Y Z : A}

/-- Joint port realizes an apart pair. -/
structure Duo (x : Port X W) (y : Port Y W) (p : Port (X ⊗ₒ Y) W) : Prop where
  left : (inl ..).trans p = x
  right : (inr ..).trans p = y

/-- Joint port realizes a triple. -/
structure Trio (x : Port X W) (y : Port Y W) (z : Port Z W)
    (p : Port (X ⊗ₒ Y ⊗ₒ Z) W) : Prop where
  left : (inl ..).trans p = x
  back : Duo y z ((inr ..).trans p)

variable {x : Port X W} {y : Port Y W} {z : Port Z W} {p : Port (X ⊗ₒ Y ⊗ₒ Z) W}

theorem Trio.first (h : Trio x y z p) : Duo x y ((t12 ..).trans p) where
  left := by rw [← trans_assoc, t12, inl_trans_tensor, refl_trans, h.left]
  right := by rw [← trans_assoc, t12, inr_trans_tensor, trans_assoc, h.back.left]

theorem Trio.outside (h : Trio x y z p) : Duo x z ((t13 ..).trans p) where
  left := by rw [← trans_assoc, t13, inl_trans_tensor, refl_trans, h.left]
  right := by rw [← trans_assoc, t13, inr_trans_tensor, trans_assoc, h.back.right]

variable [Abel A] [Measured A]
variable {I : Type}

structure Crowd (F : I → A) where
  dst : A
  len_one : len A dst = 1
  seat : ∀ i, Port (F i) dst
  two : ∀ {i j}, i ≠ j → ∃ p, Duo (seat i) (seat j) p
  three : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → ∃ p, Trio (seat i) (seat j) (seat k) p

theorem Crowd.apart {F : I → A} (c : Crowd F) {i j} (h : i ≠ j) :
    (c.seat i).Apart (c.seat j) := by
  obtain ⟨p,hp⟩ := c.two h
  exact ⟨p,hp.left,hp.right⟩

open Ctx

theorem crowd [Countable I] [TensorMeasured A] (ha : BatterySequences A)
    (F : I → A) (hf : ∀ i, len A (F i) = 1) : Nonempty (Crowd F) := by
  obtain ⟨V,hv,⟨r⟩⟩ := BatteryPack.exists_pack F hf ha
  have l (s t : Ctx I) (h k) :
      (inl ..).trans (r.get (s.pair t) k) = r.get s h := by
    rw [r.get_extend (.inl s t) h k,Emb.port_inl]
  have rr (s t : Ctx I) (h k) :
      (inr ..).trans (r.get (s.pair t) k) = r.get t h := by
    rw [r.get_extend (.inr s t) h k,Emb.port_inr]
  have hl (i : I) : Function.Injective (leaf i).lab := by rintro _ _ _; rfl
  have hp (i j : I) (h : i ≠ j) : Function.Injective ((leaf i).pair (leaf j)).lab := by
    rintro (_|_) (_|_) he
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl
  have pair (i j : I) (h : i ≠ j) : Duo (r.get _ (hl i)) (r.get _ (hl j))
      (r.get _ (hp _ _ h)) :=
    ⟨l _ _ (hl i) (hp _ _ h), rr _ _ (hl j) (hp _ _ h)⟩
  refine ⟨⟨V,hv, fun i => r.get _ (hl i), fun h => ⟨_,pair _ _ h⟩, ?_⟩⟩
  intro i j k hij hik hjk
  have ht : Function.Injective ((leaf i).pair ((leaf j).pair (leaf k))).lab := by
    rintro (_|_) (_|_) he
    · rfl
    · rename_i y
      cases y with
      | inl => exact (hij he).elim
      | inr => exact (hik he).elim
    · rename_i x _
      cases x with
      | inl => exact (hij he.symm).elim
      | inr => exact (hik he.symm).elim
    · exact congrArg Sum.inr (hp _ _ hjk he)
  refine ⟨r.get _ ht, l _ _ (hl i) ht, ?_⟩
  rw [show (inr (F i) (F j ⊗ₒ F k)).trans (r.get _ ht) = _ from rr _ _ (hp _ _ hjk) ht]
  exact pair _ _ hjk

end OAI.Probability.Langlands.Amal.Projectors
