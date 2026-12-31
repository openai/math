module

public import OAI.NumberTheory.Langlands.StorageBasic

/-!
# Twin criterion for support

Move the store by two moves agreeing on a region and disjoint elsewhere.
The two copies of any stored value agree precisely when that region is
a support. This gives tests without universal quantification over moves,
useful e.g. to show preservation of supports in embeddings of environments
with storage.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace Store

variable (S : Store)

/-- Two moves agreeing on r and separated elsewhere. -/
structure Twins (r : S.Region) (m n : S.Move) : Prop where
  agree : S.Agree r m n
  inf : S.act m ⊤ ⊓ S.act n ⊤ = S.act m r

theorem exists_twins (r : S.Region) : ∃ m n, S.Twins r m n := by
  obtain ⟨m, p, hd⟩ := S.split
  obtain ⟨n, h, h'⟩ := S.glue (r := r) (hd.mono (S.act_le ..) (S.act_le ..))
  refine ⟨m, n, h.symm, ?_⟩
  have hd' := hd.mono_right (S.act_le p rᶜ)
  calc
    S.act m ⊤ ⊓ S.act n ⊤ = S.act m ⊤ ⊓ S.act n (r ⊔ rᶜ) := by rw [sup_compl_eq_top]
    _ = _ := by
      rw [act_sup, h _ le_rfl, h' _ le_rfl, inf_sup_left, disjoint_iff.mp hd',
        sup_bot_eq, inf_eq_right.mpr (S.act_le ..)]

end Store

variable {S : Store} {α : Type*} {A : Storage S α} {x : α}
variable {r : S.Region} {m n : S.Move}

theorem Storage.Supports.of_move (hx : A.Supports (S.act m r) (A.move m x)) :
    A.Supports r x := by
  obtain ⟨s, hs, hsx⟩ := A.exists_tiny x
  obtain ⟨k, l, -, hl, hk, -⟩ := S.extend m hs
  have h := hx.inf (hsx.move m)
  have ha : S.act k (r ⊓ s) = S.act m (r ⊓ s) := hk _ inf_le_right
  rw [← S.act_inf, ← ha, ← hsx hk] at h
  have hh := h.move l
  rw [← S.mul_act, ← A.move_mul, hl, A.move_one, S.one_act] at hh
  exact hh.mono inf_le_left

theorem Store.Twins.supports_iff (h : S.Twins r m n) :
    A.Supports r x ↔ A.move m x = A.move n x := by
  refine ⟨fun hx => hx h.agree, fun he => Storage.Supports.of_move (m := m) ?_⟩
  rw [← h.inf]
  exact (A.supports_move m x).inf (he ▸ A.supports_move n x)

end OAI.NumberTheory.Langlands
