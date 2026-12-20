module

public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/-!
# Separating costs on direct sums

Given a submodular cost on a sublattice containing all blocks, we consider
direct sums with full cost equal to sum of component costs. Then the cost of
every split cut in the sublattice likewise adds. And grading along the blocks
can only reduce the cost of any cut.
-/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]

structure Separates (b : Blocks L ι) (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  block_mem : ∀ i, b.block i ∈ D
  bot : f ⊥ = 0
  submod : ∀ X ∈ D, ∀ Y ∈ D, f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y
  sum_le_top : ∑ i, f (b.block i) ≤ f ⊤

namespace Separates
variable {b : Blocks L ι} {D : Set L} {f : L → ℝ} (h : b.Separates D f)
include h

lemma iSup_le_cost {A : ι → L} (hA : ∀ i, A i ∈ D) (hle : ∀ i, A i ≤ b.block i) :
    f (⨆ i, A i) ≤ ∑ i, f (A i) := by
  classical
  suffices ∀ s : Finset ι, f (s.sup A) ≤ ∑ i ∈ s, f (A i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.bot.le
  | @insert i s hi ih =>
    have hs : s.sup A ∈ D := by
      rw [Finset.sup_eq_iSup]
      exact h.base.supClosed.iSup_mem h.base.bot_mem fun _ =>
        h.base.supClosed.iSup_mem h.base.bot_mem fun _ => hA _
    have hs' : s.sup A ≤ b.mask s :=
      Finset.sup_le fun j hj => (hle _).trans (b.block_le_mask hj)
    have hd : A i ⊓ s.sup A = ⊥ := by
      refine bot_unique ((inf_le_inf (hle i) hs').trans ?_)
      simp [block_inf_mask, hi]
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hm := h.submod _ (hA i) _ hs
    rw [hd, h.bot, zero_add] at hm
    exact hm.trans (by gcongr)

lemma sum_grade_le [LinearOrder ι] {X} (hx : X ∈ D) :
    ∑ i, f (b.block i ⊓ b.grade X) ≤ f X := by
  have step (i) : f (b.block i ⊓ b.grade X) ≤ f (b.block i) -
      (f (b.mask (Set.Iic i) ⊔ X) - f (b.mask (Set.Iio i) ⊔ X)) := by
    rw [block_inf_grade, mask_Iic, sup_assoc]
    linarith only [h.submod _ (h.block_mem i) _
      (h.base.supClosed (b.mask_mem h.base h.block_mem (Set.Iio i)) hx)]
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Finset.sum_sub_distrib, sum_prefix_diff (fun s => f (b.mask s ⊔ X)),
    mask_univ, mask_empty, top_sup_eq, bot_sup_eq]
  linarith only [h.sum_le_top]

lemma eq_sum {X} (hx : X ∈ D) (hs : b.Split X) :
    f X = ∑ i, f (b.block i ⊓ X) := by
  apply le_antisymm
  · conv_lhs => rw [← hs]
    exact h.iSup_le_cost (fun i => h.base.infClosed (h.block_mem i) hx) (fun _ => inf_le_left)
  · let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    simpa only [hs.grade] using h.sum_grade_le hx

lemma top_eq : f ⊤ = ∑ i, f (b.block i) := by
  simpa using h.eq_sum h.base.top_mem b.split_top

lemma glue_eq {A} (ha : ∀ i, A i ∈ D) :
    f (b.glue A) = ∑ i, f (b.block i ⊓ A i) := by
  rw [h.eq_sum (b.glue_mem h.base h.block_mem ha) (b.split_glue _)]
  simp

lemma grade_le [LinearOrder ι] {X} (hx : X ∈ D) : f (b.grade X) ≤ f X := by
  rw [h.eq_sum (b.grade_mem h.base h.block_mem hx) (b.split_grade _)]
  exact h.sum_grade_le hx

variable [FlagTheory.{u}]

lemma spread_grF_le [LinearOrder ι] {x} (hx : SimpleOn D x) :
    spread f (b.grF x) ≤ spread f x := by
  refine integral_mono ((b.simple_grF hx.simple).integrable_layer h.bot)
    (hx.simple.integrable_layer h.bot) fun t => ?_
  unfold layer
  rw [cut_grF]
  gcongr
  exact h.grade_le (hx.mem t)

lemma spread_mix {x : ι → F L} (hx : ∀ i, SimpleOn D (x i)) :
    spread f (b.mix x) = ∑ i, spread (fun U => f (b.block i ⊓ U)) (x i) := by
  unfold spread
  rw [← integral_finsetSum _ fun i _ => (hx i).simple.integrable_layer
    (show f (b.block i ⊓ ⊥) = 0 by simp [h.bot])]
  congr 1
  ext t
  simp [layer, cut_mix, h.glue_eq (fun i => (hx i).mem t), h.top_eq, Finset.sum_sub_distrib]

lemma spread_eq_sum {x} (hx : SimpleOn D x) (hs : b.Fits x) :
    spread f x = ∑ i, spread (fun U => f (b.block i ⊓ U)) x :=
  (congrArg (spread f) hs.mix_const).symm.trans (h.spread_mix fun _ => hx)

lemma spread_add {x} (hx : SimpleOn D x) (hs : b.Fits x) (s : ι → ℝ) :
    spread f (b.add x s) = spread f x + ∑ i, s i * f (b.block i) := by
  rw [add, h.spread_mix fun i => hx.shift (s i), h.spread_eq_sum hx hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx.simple.spread_shift (by simp [h.bot]), inf_top_eq]

lemma spread_step_le [LinearOrder ι] {x} (hx : SimpleOn D x) (hs : b.Fits x)
    {s} {T : F L → F L} (hy : SimpleOn D (T (b.add x s))) :
    spread f (b.step s T x) ≤ spread f x +
        (spread f (T (b.add x s)) - spread f (b.add x s)) / 2 := by
  have hx' := b.simpleOn_add h.base h.block_mem hx s
  have hm : SimpleOn D (halfChord (b.add x s) _) := hx'.chord hy h.base.toIsSublattice _
  rw [step, h.spread_add (b.simpleOn_grF h.base h.block_mem hm) (b.fits_grF _)]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hle := (h.spread_grF_le hm).trans
    (hx'.spread_chord_le hy h.base.toIsSublattice h.bot h.submod _)
  dsimp only at hle
  linarith only [hle, h.spread_add hx hs s]

end Separates
end OAI.NumberTheory.ShaFiniteness.Blocks
