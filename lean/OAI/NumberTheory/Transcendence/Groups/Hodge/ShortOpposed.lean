module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs

/-! Opposition criterion for short filtrations, e.g. 1-motives. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma opposed_of_short {W F G : ℤ → Submodule ℂ V}
    (mw : Monotone W)
    (wb : W (-3) = ⊥)
    (wt : W 0 = ⊤)
    (mf : Antitone F)
    (fb : F 1 = ⊥)
    (ft : F (-1) = ⊤)
    (mg : Antitone G)
    (gb : G 1 = ⊥)
    (gt : G (-1) = ⊤)
    (df : Disjoint (W (-2)) (F 0))
    (dg : Disjoint (W (-2)) (G 0))
    (sf : W (-1) ⊔ F 0 = ⊤)
    (sg : W (-1) ⊔ G 0 = ⊤)
    (d : (W (-2) ⊔ W (-1) ⊓ F 0) ⊓ (W (-2) ⊔ W (-1) ⊓ G 0) ≤ W (-2))
    (s : W (-1) ≤ W (-2) ⊔ W (-1) ⊓ F 0 ⊔ W (-1) ⊓ G 0) :
    IsOpposed W F G where
  monoW := mw
  antiF := mf
  antiG := mg
  botW := ⟨_,wb⟩
  topW := ⟨_,wt⟩
  botF := ⟨_,fb⟩
  topF := ⟨_,ft⟩
  botG := ⟨_,gb⟩
  topG := ⟨_,gt⟩
  disjoint w p q e := by
    by_cases hp : 1 ≤ p
    · exact inf_le_left.trans (sup_le le_rfl (inf_le_right.trans ((mf hp).trans (fb.le.trans bot_le))))
    by_cases hq : 1 ≤ q
    · exact inf_le_right.trans (sup_le le_rfl (inf_le_right.trans ((mg hq).trans (gb.le.trans bot_le))))
    by_cases hw : w ≤ -3
    · exact inf_le_left.trans (sup_le le_rfl (inf_le_left.trans ((mw hw).trans (wb.le.trans bot_le))))
    have : (w = -1 ∧ p = 0 ∧ q = 0) ∨ (w = -2 ∧ (p = 0 ∨ q = 0)) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact d
    · exact inf_le_left.trans (sup_le le_rfl (df.eq_bot.le.trans bot_le))
    · exact inf_le_right.trans (sup_le le_rfl (dg.eq_bot.le.trans bot_le))
  spanning w p q e := by
    by_cases hp : p ≤ -1
    · rw [top_unique (ft.ge.trans (mf hp)), inf_top_eq]
      exact le_sup_of_le_left le_sup_right
    by_cases hq : q ≤ -1
    · rw [top_unique (gt.ge.trans (mg hq)), inf_top_eq]
      exact le_sup_right
    by_cases hw : 0 ≤ w-1
    · exact le_sup_of_le_left (le_sup_of_le_left ((le_top.trans wt.ge).trans (mw hw)))
    have : (w = -1 ∧ p = 0 ∧ q = 0) ∨ (w = 0 ∧ (p = 0 ∨ q = 0)) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact s
    · rw [wt, top_inf_eq]
      exact sf.ge.trans le_sup_left
    · rw [sup_right_comm, wt, top_inf_eq]
      exact sg.ge.trans le_sup_left

end OAI.NumberTheory.Transcendence.Groups
