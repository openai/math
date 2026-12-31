module

public import OAI.NumberTheory.Langlands.Length.NExact
public import OAI.CategoryTheory.Langlands.ExactChain
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Testing quotient exactness after killing negligible subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]
variable {R : Type*} [AddCommMonoid R] [PartialOrder R]
variable {ℓ : Length C R} {F : AF C D}

/-- Exact functor killing precisely the negligible objects. -/
structure Detects (ℓ : Length C R) (F : AF C D) : Prop where
  exact : F.Exact
  null (X : C) : aid (F X) = 0 ↔ ℓ X = 0

namespace Detects

open CategoryTheory.Langlands

variable (h : ℓ.Detects F)
include h

lemma sub_bot_iff {X : C} (U : Sb X) : F.sub U = ⊥ ↔ ℓ.sb U = 0 := by
  rw [Length.sb, ← h.null]
  constructor
  · intro hU
    refine Mor.ext fun x ↦ ?_
    have hu : F.map U.incl x ∈ F.sub U := ⟨x, rfl⟩
    rw [hU] at hu
    rw [Mor.aid_apply, Mor.zero_apply]
    exact (h.exact.map_monic U.incl_monic).eq_zero.mp hu
  · intro hU
    rw [AF.sub, IsZeroA.eq_from hU (F.map U.incl), Mor.range_zero]

variable [IsCancelAdd R]

lemma sub_le_iff {X : C} (U V : Sb X) :
    F.sub U ≤ F.sub V ↔ ℓ.sb U = ℓ.sb (U ⊓ V) := by
  conv_lhs =>
    rhs
    rw [← Sb.ker_proj V, h.exact.sub_ker, ← Mor.pull_bot]
  rw [← Mor.push_le_iff, le_bot_iff, ← h.exact.sub_push, h.sub_bot_iff]
  rw [← ℓ.sb_push_add V.proj U, Sb.ker_proj, add_eq_right]

lemma sub_inj {X : C} (U V : Sb X) :
    F.sub U = F.sub V ↔ ℓ.SameSb U V := by
  have le : U ⊓ V ≤ U ⊔ V := inf_le_left.trans le_sup_left
  have e := h.sub_le_iff (U ⊔ V) (U ⊓ V)
  rw [inf_eq_right.mpr le, h.exact.sub_sup, h.exact.sub_inf] at e
  rw [SameSb, ← e, le_antisymm_iff, sup_le_iff, le_inf_iff, le_inf_iff]
  simp

variable {X Y : ℕ → C} {d : ∀ i, Mor (X i) (X (i + 1))} {e : ∀ i, Mor (Y i) (Y (i + 1))}
variable {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)}

lemma exactMod_iff :
    ExactMod (fun i => F.map (d i)) (fun i => F.sub (U i)) ↔ ℓ.NExactMod d U := by
  rw [ExactMod.map_iff' h.exact]
  simp only [h.sub_inj]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.zero, h.succ⟩⟩

lemma epi_iff (q : ∀ i, Mor (X i) (Y i)) (epi : ∀ i, (q i).Epic)
    (pull : ∀ i, (q i).pull (V i) = U i)
    (comm : ∀ i, d i ≫ₐ q (i + 1) = q i ≫ₐ e i) :
    ℓ.NExactMod d U ↔ ℓ.NExactMod e V := by
  rw [← h.exactMod_iff, ← h.exactMod_iff]
  refine ExactMod.epi_iff (fun i => F.map (q i)) (fun i => h.exact.map_epic (epi i))
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [← h.exact.sub_pull, pull]
  · rw [← F.map_seq, ← F.map_seq, comm]

lemma endo_iff (T : AF C C) (hT : T.Exact) (hl : ∀ X, ℓ (T X) = ℓ X) :
    ℓ.NExactMod (fun i => T.map (d i)) (fun i => T.sub (U i)) ↔ ℓ.NExactMod d U := by
  have t : ℓ.Detects (T.seq F) :=
    ⟨hT.seq h.exact, fun X ↦ (h.null (T X)).trans (by rw [hl])⟩
  rw [← h.exactMod_iff, ← t.exactMod_iff]
  simp only [hT.seq_sub]
  exact Iff.rfl

end Detects
end OAI.NumberTheory.Langlands.Length
