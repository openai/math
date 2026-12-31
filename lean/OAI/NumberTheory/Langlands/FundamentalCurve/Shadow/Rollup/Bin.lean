module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Tooth
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Tile
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.WordCoh

/-!
# Coherent packing on finite sets of rows

`Bin` is the essential categorical part of a packing rack. In intended
applications C is the category of neutral objects (all arrows clear).
We build finite bins, using explicit tiles identified by rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup

open scoped Ac Classical

variable {V : Type} {P : Pool V}

abbrev Fits (I : Set P.I) (x : P.Word) : Prop := ↑x.rows ⊆ I

theorem Fits.pair {I : Set P.I} {x y : P.Word} (a : Fits I x) (b : Fits I y)
    {h} : Fits I (x.pair y h) := by
  rw [Fits,Pool.Word.rows_pair,Finset.coe_union]
  exact Set.union_subset a b

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]

/-- Pack into one Z of length one. -/
structure Bin (L : V → C) (I : Set P.I) where
  Z : C
  size : len C Z = 1
  tooth (x : P.Word) : Fits I x → Tooth Z (x.objAt L)
  fuse (x y : P.Word) (d) (a b) :
    (tooth x a).Fuse (tooth y b) (tooth (x.pair y d) (a.pair b))

namespace Bin

variable [TensorMeasured C]
variable {L : V → C} {I : Set P.I}

theorem len_pos (pos : ∀ v, 0 < len C (L v)) (x : P.Word) :
    0 < len C (x.objAt L) := by
  suffices ∀ s : Shape, ∀ f : s.pos → V, 0 < len C (s.eval (fun i => L (f i))) from
    this _ x.ctx.lab
  intro s
  induction s with
  | one => simp
  | leaf => exact fun _ => pos _
  | pair s t h g =>
    intro f
    rw [Shape.eval_pair, len_tObj]
    exact mul_pos (h (fun i => f (.inl i))) (g (fun i => f (.inr i)))

theorem len_tooth (b : Bin L I) (x a) :
    len C (b.tooth x a).Y = (len C (x.objAt L))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← len_tObj, (len C).iso (b.tooth x a).e, b.size]

private theorem pick_tile (z x : P.Word) (h : x.rows ⊆ z.rows) :
    ∃ t : Tile z.ctx x.ctx, ∀ i, z.slot (t.pin i) = x.slot i := by
  obtain ⟨y,hy⟩ := P.exists_word (z.rows \ x.rows)
  have dis : Disjoint y.rows x.rows := hy.symm ▸ Finset.disjoint_sdiff.symm
  have eq : (y.pair x dis).rows = z.rows := by
    rw [Pool.Word.rows_pair,hy,Finset.union_comm,Finset.union_sdiff_of_subset h]
  obtain ⟨e,he⟩ := Pool.Word.rows_eq_iff.mp eq
  exact ⟨⟨y.ctx,e⟩,fun i => he (.inr i)⟩

omit [TensorMeasured C] in
private theorem with_word (z : P.Word) (sub : I ⊆ ↑z.rows) (hz : len C (z.objAt L) = 1) :
    Nonempty (Bin L I) := by
  choose t ht using fun x (a : Fits I x) => pick_tile z x (Set.Subset.trans a sub)
  refine ⟨⟨_,hz, fun x a => (t x a).tooth L, fun x y h a b => ?_⟩⟩
  refine Tile.fuse _ L _ (t (x.pair y h) (a.pair b)) ?_ ?_
  · exact fun i => z.injective ((ht _ (a.pair (h := h) b) (.inl i)).trans (ht _ a i).symm)
  · exact fun i => z.injective ((ht _ (a.pair (h := h) b) (.inr i)).trans (ht _ b i).symm)

theorem finite (pos : ∀ v, 0 < len C (L v))
    (supply : ∀ r, 0 < r → ∃ v, len C (L v) = r) (s : Finset P.I) :
    Nonempty (Bin L (↑s : Set P.I)) := by
  obtain ⟨u,rfl⟩ := P.exists_word s
  have p := len_pos pos u
  obtain ⟨v,hv⟩ := supply _ (inv_pos.mpr p)
  obtain ⟨i,hi,fresh⟩ := P.fresh_finset u.rows v
  refine with_word (u.pair (P.single v i hi) (by simpa)) ?_ ?_
  · rw [Pool.Word.rows_pair]; exact Finset.subset_union_left
  · change len C (u.objAt L ⊗ₒ L v) = 1
    rw [len_tObj,hv,mul_inv_cancel₀ p.ne']

