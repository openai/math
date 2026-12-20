module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Corner

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

namespace Loft

variable [Fintype ι] {a b : Multiset (Option ι)}

variable (h : Loft D n M)
include h

/-- Clear the p-free positions of one row. -/
lemma clear_row (hm : m ≤ n) (xm : x ∈ shelf D n M m) (hp : Cool D n (p.val • x))
    (hx : Cool D (d+1) x) :
    ∃ y ∈ shelf D n M m, p.val • y = p.val • x ∧ Cool D (d+1) y ∧
      ∀ a : Multiset (Option ι), a.card = d → none ∉ a → ink D a y = 0 := by
  classical
  let f (a : Multiset (Option ι)) := if none ∉ a then ink D a x else 0
  have hyp (a : Multiset (Option ι)) (ha : a.card = d) (nz : f a ≠ 0) :
      ∃ z ∈ shelf D n M n, Spark D a z ∧ ink D a z = f a := by
    dsimp only [f] at *
    split
    · rename_i hn
      rw [ite_eq_left hn] at nz
      have lo := h.grade.corner_bound (shelf_le xm).2.2 hp hn (by rwa [ha]) nz
      exact h.root lo (h.holds.tint (shelf_le xm).1 a) ((hx.tint a).mono (by omega))
    · rename_i hn; rw [ite_eq_right hn] at nz; contradiction
  obtain ⟨z, zm, hz, ez⟩ := spark_interp f hyp
  refine ⟨x-z, (shelf D n M m).sub_mem xm (shelf_anti hm zm),
    by rw [smul_sub, shelf_top zm, sub_zero], hx.sub hz, ?_⟩
  intro a ha hn
  rw [map_sub, ez a ha, show f a = _ from ite_eq_left hn, sub_self]

lemma clear_rows (hm : m ≤ n) (xm : x ∈ shelf D n M m) (hd : d ≤ n) (hp : Cool D d (p.val • x)) :
    ∃ y ∈ shelf D n M m, p.val • y = p.val • x ∧ Cool D (d+1) y ∧
      ∀ a : Multiset (Option ι), a.card = d → none ∉ a → ink D a y = 0 := by
  obtain ⟨k, hk⟩ := h.finite_depth (shelf_le xm)
  induction k generalizing x with
  | zero => exact h.clear_row hm xm (hp.mono hd) (hk.mono (Nat.zero_le _))
  | succ k ih =>
    by_cases hkd : k ≤ d
    · exact h.clear_row hm xm (hp.mono hd) (hk.mono (by omega))
    obtain ⟨y, ym, e, hy, vanish⟩ := h.clear_row hm xm (hp.mono hd) hk
    rw [← e]
    apply ih ym (by rwa [e])
    apply h.grade.dim hy
    intro a ha
    by_cases hn : none ∈ a
    · obtain ⟨a', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at ha
      rw [h.grade.peel_p hy a' (by omega), e]
      exact hp.blank a' (by omega)
    · exact vanish a ha hn

lemma climb (xm : x ∈ M) (hx : Cool D 1 x) (ha : a.card ≤ n) :
    ∃ y ∈ shelf D n M (n - a.card), Spark D a y ∧ ink D a y = x := by
  induction a using Multiset.strongInductionOn with
  | _ a ih =>
    by_cases hn : none ∈ a
    · obtain ⟨a', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at ha ⊢
      obtain ⟨z, zm, zs, ze⟩ := ih a'
        (by rw [add_comm, Multiset.singleton_add]; exact Multiset.lt_cons_self ..) (by omega)
      rw [show n - a'.card = n - (a'.card + 1) + 1 by omega] at zm
      obtain ⟨w, wm, rfl⟩ := shelf_lift zm
      obtain ⟨y, ym, e, hy, vanish⟩ := h.clear_rows (by omega) wm ha zs.cool
      refine ⟨y, ym, ⟨by rwa [Multiset.card_add, Multiset.card_singleton], ?_⟩, ?_⟩
      · intro b hb hne
        rw [Multiset.card_add, Multiset.card_singleton] at hb
        by_cases hp : none ∈ b
        · obtain ⟨b', rfl⟩ := peel_mem hp
          rw [Multiset.card_add, Multiset.card_singleton] at hb
          rw [h.grade.peel_p hy b' (by omega), e]
          exact zs.other (by omega) (fun he => hne (congrArg (· + {none}) he))
        · exact vanish b hb hp
      · rw [h.grade.peel_p hy a' le_rfl, e, ze]
    · obtain ⟨y, ym, ys, ye⟩ := h.root (small_corner hn ha) xm hx
      exact ⟨y, shelf_anti (Nat.sub_le _ _) ym, ys, ye⟩

lemma fire : Fire D n M := by
  intro a ha x xm hx
  obtain ⟨y, ym, ys, ye⟩ := h.climb xm hx ha.le
  exact ⟨y, (shelf_le ym).1, ys, ye⟩

end Loft

end OAI.NumberTheory.RankCircuits.XL.Iw
