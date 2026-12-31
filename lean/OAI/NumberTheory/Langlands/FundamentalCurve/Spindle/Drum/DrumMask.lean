module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColCylinder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollCuts
import OAI.NumberTheory.Langlands.SplitFinite

/-!
# Parts by cell labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

attribute [local instance_reducible] Sheet.col
variable {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable {X Y Z W : C}

namespace Drum

variable (d : Drum S ι X Y) (e : Drum S κ Z W)

abbrev mask (s) := d.g.split.part s

open Classical

lemma stable_mask (s) : d.g.split.Stable (d.mask s) := d.g.split.stable_part _

lemma at_mask (s) (i) :
    d.atCut i (d.mask s) = if i ∈ s then ⊤ else ⊥ := by
  split
  · exact RankIcc.ext (inf_eq_right.mpr (d.g.split.block_le_part (by assumption)))
  · exact RankIcc.ext (d.g.split.disjoint_part (s := s) (t := {i}) (by simpa)).eq_bot

lemma read_mask (a : Scroll d) (s) (j) :
    a.read (d.mask s) j = if a.k j ∈ s then ⊤ else ⊥ := by
  rw [Scroll.read,at_mask]; split <;> simp

lemma mask_prod (c k : Col) (s) :
    (d.col (c.plus k)).mask s = ((d.col c).mask s).prod ((d.col k).mask s) :=
  Split.part_prod ..

lemma pre_mask (s) (i) : d.pre i (d.mask s) =
    if i ∈ s then (d.g.cut i).dom else (d.g.cut i).ker := by
  rw [pre,d.at_mask, ← d.pre_top, ← d.pre_bot]
  split <;> simp [pre,atCut]

variable [Measured C]

lemma Good.mask {d : Drum S ι X Y} (h : d.Good) (s) :
    d.reg (d.mask s) ∧ d.cash (d.mask s) = 0 := by
  rw [d.reg_iff,d.cash_eq]
  refine ⟨⟨d.stable_mask s,fun i => ?_⟩, Finset.sum_eq_zero fun i _ => ?_⟩
  · rw [d.pre_mask]; split
    · exact (h.cell i).hi
    · exact (h.cell i).lo
  · rw [d.pre_mask,d.at_mask,Belt.ranks]; split
    · exact sub_eq_zero.mpr (h.net i)
    · simp [Sb.rk_bot]

lemma match_mask {b : IsoA Y W} {σ τ} (h : Groove d e b σ τ)
    (s t) (k : ∀ i, τ i ∈ t ↔ i ∈ s) :
    e.mask t = b.sub (d.mask s) := by
  refine (e.stable_mask t).eq_of_block ((h.stable _).mpr (d.stable_mask s)) ?_
  intro j
  obtain ⟨i,rfl⟩ := τ.surjective j
  change (e.atCut _ _).val = (e.atCut _ _).val
  rw [h.at_sub,e.at_mask,d.at_mask]
  simp only [k]; split
  · exact h.block i
  · exact (map_bot _).symm

variable [TensorMeasured C]

lemma mask_tensor (s) (t) (k : ∀ i j, toLex (i,j) ∈ t ↔ i ∈ s) :
    (d.tensor e).mask t = (d.mask s).tensor ⊤ := by
  refine ((d.tensor e).stable_mask t).eq_of_block
    (d.stable_tensor e (d.stable_mask s) e.g.split.stable_top) ?_
  rintro ⟨i,j⟩
  change ((d.tensor e).atCut (toLex (i,j)) _).val = ((d.tensor e).atCut (toLex (i,j)) _).val
  rw [d.at_cyl,at_mask,at_mask]
  simp only [k]; split
  · exact d.block_tensor e i j
  · simp

variable [Abel N] [Measured N] [Booth S]

lemma mask_cyl (c : Col) (h : d.Good) (g : e.Good)
    (s) (t) (k : ∀ i j, toLex (i,j) ∈ t ↔ i ∈ s) :
    ((d.tensor e).col c).mask t = colCylinder c W ((d.col c).mask s) := by
  rw [colCylinder, ← (d.col c).mask_tensor e s t k]
  exact match_mask _ _ (h.grooveAF c g) t t (fun _ => Iff.rfl)

end Drum

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
