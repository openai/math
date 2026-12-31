module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Mono

/-!
# Plain and bank inventories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

variable {N : Ac.{0}} [Tensor N] {r : RateCard} {c : Cost N} {w : Weave N Badge}
  {vol : (Col → ℝ) → ℝ} {j : Job}

namespace Setup

variable (h : S.Setup d T r c w j) {R : ℝ}
include h

lemma diff (a : A ⊆ T.kit.tokens) : S.net d A - A.width S.col ≤ 1 :=
  (h.legible.net_drift a).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card a)) (dials d).drift_pos.le).trans h.drift)

lemma up (a : TestWord S.face T.kit j.R' A m) (p : A.Plain) :
    UpTo j.L (S.base d A) := by
  refine (stroke S d (test_nonempty a)).up ?_
  have z := h.diff a.valid
  rw [net_plain p] at z
  refine le_trans ?_ (add_le_add (a.bound S.col) le_rfl)
  unfold Tokens.widthR
  exact_mod_cast (sub_le_iff_le_add'.mp z)

lemma fat (a : TestWord S.face T.kit R A m) (p : A.Plain)
    (k : Margin S.face j.d A) : Fat j.d (S.base d A) := by
  obtain ⟨k,b,e⟩ := k S.col.1 (by simp [face_slots])
  rw [show (S.col.1,k) = S.col from mem_singleton.mp b] at e
  have z := h.legible.net_nonneg a.valid
  rw [net_plain p] at z
  exact (stroke S d (test_nonempty a)).fat (e.trans (Rat.cast_le.mpr (sub_nonneg.mp z)))

lemma unit (a : TestWord S.face T.kit R A m) :
    r.unit (S.base d A) = (S.scale d r).unit m :=
  h.legible.unit a.valid a.marked a.slots h.sorted

lemma multi_of (a : A ⊆ T.kit.tokens) (n : A.Nonempty) :
    (T.shelf S.face).Multi (S.base d A) :=
  (stroke S d n).multi (h.legible.base a)

lemma multi (a : TestWord S.face T.kit R A m) :
    (T.shelf S.face).Multi (S.base d A) :=
  h.multi_of a.valid (test_nonempty a)

lemma bank {b : Bank} (k : Fixture T S.face j b A C m) :
    (T.shelf S.face).Bank (S.base d (A ∪ C))
      (fun i => S.base d (A ∪ b.word i)) (fun i => S.base d (C \ b.word i)) where
  total := h.multi k.total
  left i := h.multi (k.left i)
  right i := h.multi (k.right i)
  cat i := S.base_cat d (k.cat i)
  lags i := mark_lags d (k.right i).marked (k.right i).slots (k.lag i)
  privateMax := by
    intro s a i
    have a' : s = S.col.1 := mem_singleton.mp ((face_slots S) ▸ a)
    subst s
    refine ⟨_, mark_first d (k.left i).marked (k.left i).slots, fun l e => ?_⟩
    have z : Disjoint (b.word i) (A ∪ b.word l) :=
      disjoint_union_right.mpr ⟨k.disj.symm.mono_left (k.word_sub i), b.disjoint e⟩
    apply disjoint_left.mp (S.base_disjoint d z)
    unfold Bank.word; rw [mark_base (k.left i).slots]; exact mem_singleton_self _
  same := by
    intro i l
    funext t
    by_cases e : t = S.col
    · subst t
      rw [base_width,base_width, sum_union (k.disj.mono_right (k.word_sub i)),
        sum_union (k.disj.mono_right (k.word_sub l))]
      unfold Bank.word
      rw [word_one (k.left i).slots,word_one (k.left l).slots,sum_singleton,sum_singleton]
      rfl
    · rw [base_support e,base_support e]

end Setup
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
