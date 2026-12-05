module
public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.Monopole.SpinorSpace
public import OAI.Yamabe.Monopole.TorusTorsion
import OAI.Yamabe.Monopole.CharacterIdentities

namespace OAI

/-!
# Slots for rank-one wall tests

At a wall `u`, a chamber-sector chooses half of the resonant matter weights.
`discardEquiv` lists the other half, whose coordinates comprise the extra
equation imposed on the matter field. In string order, consecutive sectors
exchange the entry of just one weight pair.
-/

noncomputable section
namespace Yamabe.TorusCap.Chambers.Wall

open Yamabe.Monopole

public section

variable (u : Wall)

theorem roots_eq : u.t.roots = {u.axis} := by
  ext
  rw [TorusAngles.mem_roots, u.roots, Finset.mem_singleton]

@[expose] def root : ↥u.t.roots := ⟨u.axis, TorusAngles.mem_roots.mpr ((u.roots _).mpr rfl)⟩

theorem eq_root (a : ↥u.t.roots) : a = u.root :=
  Subtype.ext ((u.roots _).mp (TorusAngles.mem_roots.mp a.property))

theorem mem_res {a : Weight} :
    a ∈ u.t.res ↔ ∃ i, a = u.weight i ∨ a = (u.weight i).flip :=
  TorusAngles.mem_res.trans (u.resonant a)

theorem weight_injective : Function.Injective u.weight := by
  intro i j h
  have e := congrArg (fun w : Weight => w.coeff u.axis.castSucc) h
  simp only [u.axial] at e
  split at e <;> simp only [one_mul, neg_mul] at e <;> omega

theorem weight_ne_flip (i j : Fin u.n) : u.weight i ≠ (u.weight j).flip := by
  intro h
  obtain ⟨k, hk, hmove⟩ := u.moving
  have e := congrArg (fun w : Weight => w.coeff k) h
  simp only [Weight.coeff_flip, Pi.neg_apply, u.constant _ hk i j] at e
  exact hmove j (by omega)

theorem weight_eq_index {i j : Fin u.n} {a : Weight}
    (hi : a = u.weight i ∨ a = (u.weight i).flip)
    (hj : a = u.weight j ∨ a = (u.weight j).flip) : i = j := by
  rcases hi with rfl | rfl <;> rcases hj with h | h
  · exact u.weight_injective h
  · exact (u.weight_ne_flip i j h).elim
  · exact (u.weight_ne_flip j i h.symm).elim
  · apply u.weight_injective
    simpa only [Weight.flip_flip] using congrArg Weight.flip h

theorem natAbs_weight (i : Fin u.n) (hi : i.val = 0 ∨ i.val + 1 = u.n) :
    ((u.weight i).coeff u.axis.castSucc).natAbs = u.n - 1 := by
  rw [u.axial]
  split <;> simp only [one_mul, neg_mul] <;> omega

theorem natAbs_flip (i : Fin u.n) (hi : i.val = 0 ∨ i.val + 1 = u.n) :
    ((u.weight i).flip.coeff u.axis.castSucc).natAbs = u.n - 1 := by
  rw [Weight.coeff_flip, Pi.neg_apply, Int.natAbs_neg]
  exact u.natAbs_weight i hi

variable (k : Fin (u.n + 1))

/-- Weight of the discarded coordinate of each resonant pair. -/
@[expose] def discard (i : Fin u.n) : Weight :=
  if i.val < k.val then (u.weight i).flip else u.weight i

theorem discard_eq (i : Fin u.n) :
    u.discard k i = u.weight i ∨ u.discard k i = (u.weight i).flip := by
  unfold discard
  split
  · exact .inr rfl
  · exact .inl rfl

theorem discard_injective : Function.Injective (u.discard k) := by
  intro i j h
  apply u.weight_eq_index (u.discard_eq k i)
  rw [h]
  exact u.discard_eq k j

theorem discard_mem (i : Fin u.n) :
    u.discard k i ∈ u.t.res \ (u.sector k).plus u.t := by
  rw [Finset.mem_sdiff, u.mem_res, u.plus]
  refine ⟨⟨i, u.discard_eq k i⟩, ?_⟩
  rintro ⟨j, h⟩
  have e : i = j := by
    apply u.weight_eq_index (u.discard_eq k i)
    split at h
    · exact .inl h
    · exact .inr h
  subst j
  unfold discard at h
  split at h
  · exact u.weight_ne_flip i i h.symm
  · exact u.weight_ne_flip i i h

theorem discard_bijective :
    Function.Bijective (fun i : Fin u.n =>
      (⟨u.discard k i, u.discard_mem k i⟩ : ↥(u.t.res \ (u.sector k).plus u.t))) := by
  constructor
  · exact fun _ _ h => u.discard_injective k (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    rw [Finset.mem_sdiff, u.mem_res, u.plus] at ha
    rcases ha with ⟨⟨i, hi⟩, hnp⟩
    refine ⟨i, Subtype.ext ?_⟩
    change u.discard k i = a
    rcases hi with rfl | rfl
    · unfold discard
      split
      · next h => exact (hnp ⟨i, (ite_eq_left h).symm⟩).elim
      · rfl
    · unfold discard
      split
      · rfl
      · next h => exact (hnp ⟨i, (ite_eq_right h).symm⟩).elim

/-- Reindex the matter equation in string order. -/
@[expose] def discardEquiv : Fin u.n ≃ ↥(u.t.res \ (u.sector k).plus u.t) :=
  Equiv.ofBijective _ (u.discard_bijective k)

theorem discardEquiv_apply (i : Fin u.n) :
    (u.discardEquiv k i : Weight) = u.discard k i := rfl

/-- Spinor row in string order. -/
def slot : Spinor →L[ℝ] (Fin u.n → ℂ) :=
  .pi fun i => (Spinor.proj (u.discard k i)).restrictScalars ℝ

theorem slot_apply (w : Spinor) (i : Fin u.n) :
    u.slot k w i = w (u.discard k i) :=
  Spinor.proj_apply _ _

end

end Yamabe.TorusCap.Chambers.Wall

end

end OAI
