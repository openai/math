module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDiamond

/-!
# Diamond cell quotient bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths

lemma tensor_desc_cell {C : Ac} [Abel C] [SemTensor C] [TensorRightExact C]
    {X Y Z A B M N : C}
    {i : Mor A X} {j : Mor B Y} {p : Mor X M} {q : Mor Y N}
    (hx : ExactA i p) (hp : p.Epic) (hy : ExactA j q) (hq : q.Epic)
    (f : Mor (X ⊗ₒ Y) Z) (hi : i ▷ₐ Y ≫ₐ f = 0) (hj : X ◁ₐ j ≫ₐ f = 0) :
    ∃ g, (p ⊗ₐ q) ≫ₐ g = f := by
  obtain ⟨e, ep⟩ := tRight_rightExact Y hx hp
  let t := e.desc ep f hi
  have ht : p ▷ₐ Y ≫ₐ t = f := e.seq_desc ep f hi
  have hz : M ◁ₐ j ≫ₐ t = 0 := by
    have he : (p ▷ₐ B).Epic := (tRight_rightExact B hx hp).2
    apply he.cancel.mp
    rw [Mor.seq_zero, ← Mor.seq_assoc, ← tMap_seq, Mor.aid_seq, Mor.seq_aid]
    rw [← ht, ← Mor.seq_assoc, ← tMap_seq, Mor.seq_aid, Mor.aid_seq] at hj
    exact hj
  obtain ⟨d, dp⟩ := tLeft_rightExact M hy hq
  refine ⟨d.desc dp t hz, ?_⟩
  have a : p ⊗ₐ q = p ▷ₐ Y ≫ₐ (tLeft M).map q := by
    change _ = p ▷ₐ Y ≫ₐ M ◁ₐ q
    rw [← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  rw [a, Mor.seq_assoc, d.seq_desc, ht]

lemma exact_cell {C : Ac} [Abel C] {X : C} {x a : Sb X} (h : a ≤ x) :
    ExactA (Sb.ofLE h) (x.incl ≫ₐ a.proj).factor := by
  rw [ExactA.iff_range, Mor.ker_factor, Mor.ker_seq, Sb.ker_proj,
    ← x.incl_monic.pull_push (Sb.ofLE h).range, ← Mor.range_seq, Sb.ofLE_incl, Sb.range_incl]

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {X Y Z M N : C} {h : ℝ}

/-- A cell in a diamond, in quotient form. The window-comparison image may
have extra relations of its own; the cell bound only needs right exactness. -/
lemma diamond_cell {a x : Sb X} {b y : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (ha : a ≤ x) (hb : b ≤ y)
    {z : Sb (X ⋆ₒ Y)} (h₁ : diamond h a y ≤ z) (h₂ : diamond h x b ≤ z) :
    ∃ f : Mor ((a.proj.push x).obj ⊗ₒ (b.proj.push y).obj)
        (z.proj.push (diamond h x y)).obj, f.Epic := by
  let t := winComp h x.obj y.obj ≫ₐ (x.incl ⋆ₐ y.incl) ≫ₐ z.proj
  have r₁ : Sb.ofLE ha ▷ₐ y.obj ≫ₐ t = 0 := by
    unfold t
    rw [← Mor.seq_assoc, ← winComp_nat (killed_cut_mono hx ha) hy hx hy, Mor.seq_assoc,
        ← Mor.seq_assoc ((Sb.ofLE ha) ⋆ₐ aid y.obj), ← sMap_seq, Sb.ofLE_incl, Mor.aid_seq,
        ← Mor.seq_assoc, ← Mor.range_le_ker_iff, Sb.ker_proj]
    exact h₁
  have r₂ : x.obj ◁ₐ Sb.ofLE hb ≫ₐ t = 0 := by
    unfold t
    rw [← Mor.seq_assoc, ← winComp_nat hx (killed_cut_mono hy hb) hx hy, Mor.seq_assoc,
        ← Mor.seq_assoc (aid x.obj ⋆ₐ (Sb.ofLE hb)), ← sMap_seq, Sb.ofLE_incl, Mor.aid_seq,
        ← Mor.seq_assoc, ← Mor.range_le_ker_iff, Sb.ker_proj]
    exact h₂
  obtain ⟨g, hg⟩ := tensor_desc_cell (exact_cell ha) (Mor.factor_epic _)
    (exact_cell hb) (Mor.factor_epic _) t r₁ r₂
  have r : g.range = z.proj.push (diamond h x y) := by
    rw [← ((x.incl ≫ₐ a.proj).factor_epic.tensor (y.incl ≫ₐ b.proj).factor_epic).range_seq, hg,
        diamond, ← Mor.range_seq, Mor.seq_assoc]
  have ex : (x.incl ≫ₐ a.proj).range = a.proj.push x := by rw [Mor.range_seq, Sb.range_incl]
  have ey : (y.incl ≫ₐ b.proj).range = b.proj.push y := by rw [Mor.range_seq, Sb.range_incl]
  rw [← r, ← ex, ← ey]
  exact ⟨_, g.factor_epic⟩
end OAI.NumberTheory.Langlands.LatticeModifications
