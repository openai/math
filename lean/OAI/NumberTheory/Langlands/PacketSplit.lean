module

public import OAI.NumberTheory.Langlands.Regularize
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Split constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat}

theorem place_top_axis {a : Mat} (e : Frame a) :
    (place e ⊤ : Cut S) = axis e.finite_range.toFinset := by
  ext; rw [mem_place_top, mem_axis, Set.Finite.coe_toFinset]

theorem prod_axis_exists (K L : Finset Key) :
    ∃ M, (axis K : Cut S).prod (axis L) = axis M := by
  unfold axis
  rw [← place_prod, S.prod_top_top]
  exact ⟨_, place_top_axis _⟩

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace OAI.NumberTheory.Langlands.RawPP.Height

open ArithmeticIntersections.Packet Cut

variable {S : PP Mat} (h : S.Height)
variable {X Y Z : Cut S} {I J : Ivl S}

/-- Y decomposes into X and a flat complement. -/
def Slice (X Y : Cut S) : Prop :=
  ∃ U, h.Flat U ∧ X ⊔ U = Y ∧ Disjoint X U

theorem slice_axis {K L : Finset Key} (e : K ⊆ L) : h.Slice (axis K) (axis L) := by
  classical
  refine ⟨axis (L \ K), h.flat_axis _, ?_, ?_⟩
  · rw [← axis_union, Finset.union_sdiff_of_subset e]
  · rw [disjoint_iff, ← axis_inter]
    simp

variable {h}

theorem Slice.trans (a : h.Slice X Y) (b : h.Slice Y Z) : h.Slice X Z := by
  obtain ⟨U, u, rfl, d⟩ := a
  obtain ⟨V, v, rfl, e⟩ := b
  exact ⟨_, u.sup v, (sup_assoc ..).symm, d.disjoint_sup_right_of_disjoint_sup_left e⟩

theorem Slice.shrink (a : h.Slice X Z) (y : h.Flat Y) (e : X ≤ Y) (f : Y ≤ Z) :
    h.Slice X Y := by
  obtain ⟨U, u, rfl, d⟩ := a
  exact ⟨_, u.inf y, (sup_inf_assoc_of_le U e).symm.trans (inf_eq_right.mpr f),
    d.mono_right inf_le_left⟩

theorem Split.slice (x : h.Split X) (y : h.Flat Y) (e : X ≤ Y) : h.Slice X Y := by
  classical
  obtain ⟨K, k⟩ := x.compl
  have l : Y ≤ axis Y.keys := le_axis.mpr Y.in_keys
  exact (Slice.trans k (h.slice_axis (Finset.subset_union_left (s₂ := Y.keys)))).shrink y e
    (l.trans (axis_mono Finset.subset_union_right))

theorem Split.of_slice (y : h.Split Y) (x : h.Flat X) (k : h.Slice X Y) : h.Split X := by
  obtain ⟨K, l⟩ := y.compl
  exact ⟨x, K, k.trans l⟩

theorem Split.prod (x : h.Split X) (y : h.Split Y) : h.Split (X.prod Y) := by
  obtain ⟨K, U, u, e, d⟩ := x.compl
  obtain ⟨L, V, v, f, g⟩ := y.compl
  obtain ⟨M, m⟩ := prod_axis_exists (S := S) K L
  refine ⟨x.flat.prod y.flat, M, _, u.prod v, ?_, ?_⟩
  · rw [prod_sup_prod, e, f, m]
  · rw [disjoint_iff, prod_inf_prod, d.eq_bot, g.eq_bot, prod_bot_bot]

variable (h)

@[simp] theorem split_axis (K) : h.Split (axis K) := ⟨h.flat_axis K, K, h.slice_axis le_rfl⟩

@[simp] theorem split_unit : h.Split Cut.unit := by simpa only [axis_singleton_zero] using h.split_axis {0}

@[simp] theorem split_bot : h.Split ⊥ := by simpa using h.split_axis ∅

variable {h}

theorem SplitI.flat (k : h.SplitI I) : h.FlatI I := ⟨k.1.flat, k.2.flat⟩

@[simp] theorem splitI_ivl : h.SplitI X.ivl ↔ h.Split X :=
  ⟨fun k => k.2, fun k => ⟨h.split_bot, k⟩⟩

theorem Split.ivl (x : h.Split X) : h.SplitI X.ivl := splitI_ivl.mpr x

theorem SplitI.prod (i : h.SplitI I) (j : h.SplitI J) : h.SplitI (I.prod J) :=
  ⟨i.1.prod j.1, i.2.prod j.2⟩

/-- The interval is the copy of a split absolute complement piece. -/
theorem SplitI.exists_compl (i : h.SplitI I) :
    ∃ Y, h.Split Y ∧ I.lo ⊔ Y = I.hi ∧ Disjoint I.lo Y := by
  obtain ⟨Y, y, e, d⟩ := i.1.slice i.2.flat I.le
  exact ⟨Y, i.2.of_slice y ⟨_, i.1.flat, (sup_comm ..).trans e, d.symm⟩, e, d⟩

end OAI.NumberTheory.Langlands.RawPP.Height
