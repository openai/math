module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.BiAF

/-!
# The additive category of rows in one grade

`Rows.block g` on objects which are zero or representable as a row of grade g.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Rows

variable {C : Ac} [Tensor C] [Rows C]
variable {g h : Grade C} {X Y : C}

/-- Up to iso, a row of the given grade or zero. -/
def Pure (g : Grade C) (X : C) : Prop :=
  IsZeroA X ∨ ∃ A : Row C, A.grade = g ∧ Nonempty (IsoA A.obj X)

theorem pure_zero (g : Grade C) : Pure g 0 := Or.inl (.zero _)

theorem _root_.OAI.NumberTheory.Langlands.Row.rows_pure (A : Row C) (ha : A.grade = g) : Pure g A.obj :=
  Or.inr ⟨A, ha, ⟨.refl _⟩⟩

namespace Pure

theorem iso (hx : Pure g X) (e : IsoA X Y) : Pure g Y := by
  rcases hx with h | ⟨A, ha, ⟨i⟩⟩
  · exact Or.inl (h.of_iso e.symm)
  · exact Or.inr ⟨A, ha, ⟨i.trans e⟩⟩

theorem bip_left_zero (hy : Pure g Y) (hx : IsZeroA X) : Pure g (bip X Y) := by
  refine hy.iso ⟨bip.inr, bip.snd, bip.inr_snd X Y, ?_⟩
  have := bip.total X Y
  rwa [hx.eq_from bip.inl, Mor.seq_zero, zero_add] at this

theorem bip (hx : Pure g X) (hy : Pure g Y) : Pure g (bip X Y) := by
  by_cases hx' : IsZeroA X
  · exact hy.bip_left_zero hx'
  by_cases hy' : IsZeroA Y
  · exact (hx.bip_left_zero hy').iso (bip.swap ..)
  obtain ⟨A, ha, ⟨i⟩⟩ := hx.resolve_left hx'
  obtain ⟨B, hb, ⟨j⟩⟩ := hy.resolve_left hy'
  have hab : A.Same B := ha.trans hb.symm
  exact (hab.sum.rows_pure ha).iso (bip.iso i j)

theorem tensor (hx : Pure g X) (hy : Pure h Y) : Pure (g * h) (X ⊗ₒ Y) := by
  rcases hx with hx|⟨A, ha, ⟨i⟩⟩
  · exact Or.inl ((tRight Y).map_isZero hx)
  rcases hy with hy|⟨B, hb, ⟨j⟩⟩
  · exact Or.inl ((tLeft X).map_isZero hy)
  exact ((A * B).rows_pure (by simp [ha, hb])).iso (i.tensor j)

end Pure

@[instance_reducible] def blockSub (g : Grade C) : FullSub C where
  mem := Pure g
  zero := pure_zero g
  add := Pure.bip

@[instance_reducible] def block (g : Grade C) : Ac :=
  (blockSub g).cat

@[instance_reducible] def blockIncl (g : Grade C) : AF (block g) C :=
  (blockSub g).incl

theorem pure_block (X : block g) : Pure g (blockIncl g X) :=
  X.2

@[instance_reducible] def _root_.OAI.NumberTheory.Langlands.Row.block (A : Row C) (ha : A.grade = g) : block g :=
  ⟨A.obj, A.rows_pure ha⟩

@[instance_reducible]
def blockTensor (g h : Grade C) : BiAF (block g) (block h) (block (g * h)) where
  obj X Y := ⟨_, (pure_block X).tensor (pure_block Y)⟩
  map f k := (blockIncl g).map f ⊗ₐ (blockIncl h).map k
  map_aid X Y := tMap_aid X.1 Y.1
  map_seq f f' k k' :=
    tMap_seq ((blockIncl g).map f) ((blockIncl g).map f')
      ((blockIncl h).map k) ((blockIncl h).map k')
  add_map f f' k := add_tMap ((blockIncl g).map f) ((blockIncl g).map f') ((blockIncl h).map k)
  map_add f k k' := tMap_add ((blockIncl g).map f) ((blockIncl h).map k) ((blockIncl h).map k')

end Rows

end OAI.NumberTheory.Langlands
