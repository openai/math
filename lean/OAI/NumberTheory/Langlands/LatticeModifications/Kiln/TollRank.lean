module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.TollCost

/-!
# Ranks in fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

lemma rank_pile {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] (G : Palet N C)
    {ι : Type} [Fintype ι] (X : ι → N) :
    G.rank (bipro X) = ∑ i, G.rank (X i) := by
  apply mul_left_cancel₀ G.pos.ne'
  rw [← G.len_ev, (len C).iso (G.ev.biproIso X), Length.apply_bipro, Finset.mul_sum]
  simp only [G.len_ev]

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}
variable {L : Face} {c : Cell Badge} {J : Finset Badges} {a g : ℝ}

namespace Baked

variable (b : Baked U S d r p v)
include b

lemma term (x : S.Unary s X) (q : Load S X Y) (j : J ⊆ S.inventory.powerset) :
    Level U (scale r X) (fun i => (p i).G.rank ((p i).g.mill.term Y J)) (v s (width Y)) :=
  ((b.rank (q.unary x)).unit (q.scale_eq b.rise)).congr (b.burns.mono fun i hb => by
    dsimp only [Mill.term]
    rw [(p i).G.isRank.tensor,hb.light _ j,mul_one]
    rfl)

lemma cols (x : S.Unary s X) (q : Load S X Y) (j : J ⊆ S.inventory.powerset) (K) :
    Level U (scale r X) (fun i => (p i).G.rank ((p i).g.mill.problem Y J K).col)
      (bits K * v s (width Y)) := by
  simp only [Problem.col, rank_pile]
  exact Level.sum_const fun _ => b.term x q j

lemma column (f : S.Fee s L c a g) :
    Level U (scale r c.A) (fun i => (p i).G.rank ((p i).g.mill.cell c).col)
      (bits c.G * curve v s L a) := by
  rw [curve, ← f.width_base]
  exact b.cols f.base (.refl f.base.sub) (fee_fits f).grains c.G

lemma null [ChartKit] [SemiRotorKit.{0,0}] [Mirror.BoardKit] (f : S.Fee s L c a g) :
    Cap U (scale r c.A) (fun i => ((p i).g.mill.cell c).null (p i).G.counter)
      (curve v s L (a-c.G.card*g)) :=
  ((b.column f).cap.sub (b.cell f)).mono (by simp [iceScore])

lemma rows (f : S.Fee s L c a g) (j : J ⊆ c.G) :
    Level U (scale r c.A) (fun i => (p i).G.rank ((p i).g.mill.problem c.A c.G J).row)
      (pairs J * curve v s L (a+g)) := by
  simp only [Problem.row, rank_pile]
  refine Level.sum_const fun e => ?_
  rw [curve, ← fee_add f (j e.mates.mem)]
  exact b.term f.base (fee_load f (j e.mates.mem)) (fee_fits f).grains

lemma drop [ChartKit] [SemiRotorKit.{0,0}] [Mirror.BoardKit] (f : S.Fee s L ⟨X,insert Y J⟩ a g) (y : Y ∉ J) :
    Cap U (scale r X)
      (fun i => (p i).G.rank ((p i).g.weave.v ⟨X,J⟩) -
        (p i).G.rank ((p i).g.weave.v ⟨X,insert Y J⟩))
      (curve v s L (a+g-J.card*g) - curve v s L (a-J.card*g)) := by
  have old := b.cols f.base (.refl f.base.sub) (fee_fits f).grains J
  have new := (b.cols f.base (fee_step f) (fee_fits f).grains J).add
    (b.rows f (Finset.subset_insert ..))
  have wa : width X = ray L a := f.width_base
  have wb : width (X ∪ Y) = ray L (a+g) := fee_add f (Finset.mem_insert_self ..)
  dsimp only at old new
  rw [wa] at old
  rw [wb] at new
  refine (((new.cap.sub (b.stack f y)).sub old.floor).of_le scale_pos ?_).mono ?_
  · filter_upwards [b.burns] with i hb
    rw [← (p i).G.isRank.bip]
    exact hb.firm _ _ _ y (fee_fits f) (fee_apart f y)
  · apply le_of_eq
    simp only [coalScore,curve]
    ring

lemma fresh (x : S.Unary s X) :
    Level U (scale r X)
      (fun i => (p i).G.rank ((p i).g.weave.v ⟨X,∅⟩)) (v s (width X)) := by
  have z := b.cols x (.refl x.sub) (Finset.empty_subset _) ∅
  rw [show bits (∅ : Finset Badges) = 1 by simp [bits,Bits],one_mul] at z
  refine z.congr (b.burns.mono fun i hb => ?_)
  have fit : (Cell.mk X ∅).Fits S.inventory := ⟨x.sub,Finset.empty_subset _, by simp⟩
  exact (p i).G.isRank.iso ⟨_,_,hb.signed.plain x.sub,hb.signed.split fit⟩

end Baked
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
