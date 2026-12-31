module

public import OAI.NumberTheory.Langlands.Transverse.Augment
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import Mathlib.Tactic.LinearCombination

/-!
# Projecting at a shorter width by putting a dummy input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {T : TensorPP P.toRawPP} {L : P.Length} {X Y Z D W A : C}

/-- Loss under split epic map. -/
theorem Eval.post (h : Eval r T L) {f : Mor X Y} {s : Mor Y X} (e : s ≫ₐ f = aid _)
    (p : P.pred X) :
    L p - scale L * (r X - r Y) ≤ L (P.map f p) := by
  have eq : P.map f ⊤ = ⊤ := by
    apply top_unique
    simpa only [← P.map_seq, e, P.map_aid] using
      P.map_mono f (show P.map s ⊤ ≤ ⊤ from le_top)
  have top := L.add f ⊤
  rw [eq, h.top, h.top] at top
  linear_combination L.add f p - top +
    h.mono (inf_le_inf_right (P.pre f ⊥) (show p ≤ ⊤ from le_top))

theorem Projects.shorter {f : Mor (bip X Y ⊗ₒ W) Z}
    (hf : Projects r f (r Z) 0) (hw : r W = 1)
    {g : Mor Z A} {s : Mor A Z} (hg : s ≫ₐ g = aid _)
    {i : Mor D Y} {j : Mor Y D} (hi : i ≫ₐ j = aid _)
    (hd : r A + r D = r Z)
    (hk : i ▷ₐ W ≫ₐ bip.inr ▷ₐ W ≫ₐ f ≫ₐ g = 0) :
    Projects r (bip.inl ▷ₐ W ≫ₐ f ≫ₐ g) (r A) 0 := by
  rw [projects_iff_image]
  intro Q T L h p η hp
  let d := Q.map i ⊤
  have hb := hp.prod ((Balanced.ambient h ⊤).split h hi) h
  rw [hd, add_zero] at hb
  have low := hf.image h hb
  rw [hw, mul_one, L.prod, h.split_len hi, h.top] at low
  have loss := h.post hg (Q.map f (T.cyl W (Q.prod p d)))
  rw [← Q.map_seq] at loss
  have e : Q.map (f ≫ₐ g) (T.cyl W (Q.prod p d)) =
      Q.map (bip.inl ▷ₐ W ≫ₐ f ≫ₐ g) (T.cyl W p) := by
    unfold d
    rw [Q.prod_eq_sup, T.cyl_sup, Q.map_sup, T.cyl_map, T.cyl_map, T.cyl_map,
      ← Q.map_seq, ← Q.map_seq, ← Q.map_seq, hk, Q.map_zero, sup_bot_eq]
  rw [e, ← hd] at loss
  unfold d at loss
  rw [hw]
  linear_combination low + loss

end OAI.NumberTheory.Langlands.Transverse
