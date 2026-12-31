module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Levels
import OAI.NumberTheory.Langlands.PressureBook

/-! # Tail bounds by approximation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma TailLE.of_lower {A : Type*} [Lattice A] [Ranked A] [Lowers A] {x y z : A} {m s : ℝ}
    (hs : 0 < s) (hx : x ≤ lower s z)
    (hl : ∀ δ, 0 < δ → TailLE (lower δ x) y (m + δ)) : TailLE x y m := by
  let C := clip z y s / s
  have hc : TailLE x y C := (TailLE_of_lower z y hs).le hx le_rfl
  intro t ht
  by_contra! g
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt (sub_pos.mpr g) (C + t)
  have hit := clip_mono x y (le_add_of_nonneg_right hδ.le (a := t))
  rw [show clip x y (t + δ) = clip x y δ + clip (lower δ x) y t by
    unfold clip
    rw [lower_add ht.le hδ.le]; ring] at hit
  linarith only [hd,hit,hc δ hδ,hl δ hδ t ht]

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
  {M : Farm O} {X : Type*} {w : Ward M X} {D : Set X}
variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A}

lemma Ready.tail_of_lower (h : w.Ready D) (r : P.Rich D) (d : VDivR M.param) (a : A) (b : ℝ)
    (hl : ∀ δ, 0 < δ → TailLE (lower δ (w.tab P D d)) a (b + δ)) :
    TailLE (w.tab P D d) a b := by
  refine TailLE.of_lower (z := w.tab P D (w.dip (-1) d)) one_pos ?_ hl
  rw [← h.tab_dip r zero_le_one]
  simp [Ward.dip, neg_div]


lemma Local.upper (hl : w.Local P D) (h : w.Ready D) (r : P.Rich D) :
    w.Upper P D :=
  ⟨h,r,fun d e _ hw hw' =>
    hl d e (fun _ _ => ⟨Farm.mild_of_weak hw _, Farm.mild_of_weak hw' _⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ward
