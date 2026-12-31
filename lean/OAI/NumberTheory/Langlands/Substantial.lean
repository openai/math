module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.NormNum

/-!
# The slots really are there

Applies even to one yearly viewer. Even among endomorphisms of
the tensor unit, a viewer has arrows with nonempty support,
reservable separately in *each* bank. Thus supply by banks is
meaningful. This also rules out accidental degeneracy into a store
with no slots.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

theorem Active.Commute.on_unit {N C : Ac} [Tensor N] {F : AF N C}
    {A : Active F} {f g : Mor (F (tUnit N)) (F (tUnit N))}
    (h : A.Commute f g) :
    f ≫ₐ g = g ≫ₐ f := by
  have h' := A.wl_unit g
  have k := congrArg (· ≫ₐ F.map (tRUnit _).hom) h.eq
  rw [tLUnit_tUnit] at h'
  rw [Mor.seq_assoc, Mor.seq_assoc, h', A.wr_unit, raₐ% h', raₐ% A.wr_unit] at k
  exact (F.iso _).hom_isIso.cancel_left.mp k

namespace LatticeModifications.Bench.Eye

variable {B : Bench} {H : Heart} (e : B.Eye H)

open bip in
private theorem matrix_pair {X Y : H.C} (u : IsoA Y (bip X X)) (h : 0 < len H.C X) :
    ∃ f g : Mor Y Y, f ≫ₐ g ≠ g ≫ₐ f := by
  refine ⟨u.hom ≫ₐ fst ≫ₐ inr ≫ₐ u.inv, u.hom ≫ₐ snd ≫ₐ inl ≫ₐ u.inv, fun he => ?_⟩
  have k : aid X = 0 := by
    simpa [Mor.seq_assoc] using congrArg (fun z => inl ≫ₐ u.inv ≫ₐ z ≫ₐ u.hom ≫ₐ fst) he
  exact h.ne' (by simpa using congrArg (len H.C).rk k)

theorem substantial {b} (hb : B.S.Bank b) :
    ∃ f : Mor (e.eval (tUnit _)) (e.eval (tUnit _)),
      e.store.Supports b f ∧ ¬ e.store.Supports ⊥ f := by
  obtain ⟨X,hX⟩ := B.has_rank (1 / 2) (by norm_num)
  obtain ⟨i⟩ := B.iso (X := tUnit _) (Y := bip X X) (by
    rw [B.rank_unit, B.rank_bip, hX]
    norm_num)
  obtain ⟨f,g,k⟩ := matrix_pair ((e.view.iso i).trans (e.eval.bipIso _ _)) (by
    rw [e.len_eval, hX]
    exact mul_pos e.scale_pos (by norm_num))
  obtain ⟨m,hm⟩ := hb
  refine ⟨_, (e.store.supports_move (X := tUnit _) (Y := tUnit _) m f).mono hm,
    fun h => k (e.store.move_injective (X := tUnit _) (Y := tUnit _) m ?_)⟩
  dsimp only
  rw [e.store.move_seq, e.store.move_seq]
  exact (Stored.Supports.commute_all h _).on_unit

include e in
theorem bank_ne_bot {b} (hb : B.S.Bank b) : b ≠ ⊥ := by
  rintro rfl
  obtain ⟨_,ha,hb⟩ := e.substantial hb
  exact hb ha

end LatticeModifications.Bench.Eye

end OAI.NumberTheory.Langlands
