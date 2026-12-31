module

public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.Store.Pi

/-!
# Finiteness properties of stores

* No proper self-embedding on a tiny region.
* A move fixing the complement of a tiny region is a permutation.
* In concrete stores we can also pull tiny regions back across moves
  (`Pulls`). Then also values supported in the image can be pulled back.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Store

variable {S : Store} {m : S.Move} {r s : S.Region}

theorem act_le_act : S.act m r ≤ S.act m s ↔ r ≤ s := by
  rw [← inf_eq_left, ← act_inf, (S.act_injective m).eq_iff, inf_eq_left]

theorem Tiny.act_eq (hr : S.Tiny r) (hm : S.act m r ≤ r) : S.act m r = r := by
  obtain ⟨k, l, e, -, hk, hk'⟩ := S.extend m hr
  have htop : S.act k ⊤ = ⊤ := by
    have h := S.act_le k (S.act l ⊤)
    rw [← mul_act, e, one_act] at h
    exact top_unique h
  rw [← sup_compl_eq_top (x := r), act_sup, hk _ le_rfl,
    hk' _ (compl_le_compl (sup_le le_rfl hm)), one_act, sup_compl_eq_top] at htop
  have := congrArg (· ⊓ r) htop
  rw [inf_sup_right, compl_inf_eq_bot, sup_bot_eq, top_inf_eq, inf_eq_left.mpr hm] at this
  exact this

theorem Tiny.act_eq_of_agree (hr : S.Tiny r) (hm : S.Agree rᶜ m 1) :
    S.act m r = r := by
  apply hr.act_eq
  have h := S.act_disjoint m (disjoint_compl_right (a := r))
  rw [hm _ le_rfl, one_act] at h
  exact disjoint_compl_right_iff.mp h

theorem Tiny.perm (hr : S.Tiny r) (hm : S.Agree rᶜ m 1) :
    ∃ n, m * n = 1 ∧ n * m = 1 := by
  obtain ⟨k, l, hk, hl, h, h'⟩ := S.extend m hr
  rw [hr.act_eq_of_agree hm, sup_idem] at h'
  have g := h.sup (h'.trans hm.symm)
  rw [sup_compl_eq_top] at g
  obtain rfl : k = m := S.move_ext (funext fun _ => g _ le_top)
  exact ⟨l, hk, hl⟩

/-- A tiny region in the image of the store comes by moving a tiny region. -/
class Pulls (S : Store) : Prop where
  pull {m : S.Move} {t : S.Region} (ht : S.Tiny t) (hm : t ≤ S.act m ⊤) :
    ∃ r, S.Tiny r ∧ S.act m r = t

instance {ι : Type*} {T : ι → Store} [∀ i, Pulls (T i)] : Pulls (pi T) where
  pull {m t} ht hm := by
    choose r hr he using fun i => Pulls.pull (ht i) (hm i)
    exact ⟨r, hr, funext he⟩

instance {ι : Type*} {U : UFrame ι} {T : ι → Store} [∀ i, Pulls (T i)] :
    Pulls (U.store T) where
  pull := by ultra with i; exact @Pulls.pull (T i) _

end OAI.NumberTheory.Langlands.Store

namespace OAI.NumberTheory.Langlands.Storage

variable {S : Store} {α : Type*} {A : Storage S α} {r : S.Region} {m : S.Move} {x : α}

theorem supports_move_iff :
    A.Supports (S.act m r) (A.move m x) ↔ A.Supports r x := by
  refine ⟨fun h => ?_, fun h => h.move m⟩
  obtain ⟨t, ht, hx⟩ := A.exists_tiny x
  have h' := h.inf (hx.move m)
  rw [← Store.act_inf] at h'
  obtain ⟨k, l, -, hl, hk, -⟩ := S.extend m ht
  rw [← hx hk, ← hk _ inf_le_right] at h'
  have h'' := h'.move l
  rw [← Store.mul_act, ← move_mul, hl, Store.one_act, move_one] at h''
  exact h''.mono inf_le_left

theorem Supports.pull [S.Pulls] (hx : A.Supports (S.act m r) x) :
    ∃ y, A.Supports r y ∧ A.move m y = x := by
  obtain ⟨t, ht, htr, hx'⟩ := hx.shrink
  obtain ⟨s, hs, rfl⟩ := Store.Pulls.pull ht (htr.trans (S.act_le m r))
  obtain ⟨k, l, hk, hl, h, -⟩ := S.extend m hs
  have hy := hx'.move l
  rw [← h s le_rfl, ← Store.mul_act, hl, Store.one_act] at hy
  refine ⟨_, hy.mono (Store.act_le_act.mp htr), ?_⟩
  rw [← hy h, ← move_mul, hk, move_one]

end OAI.NumberTheory.Langlands.Storage
