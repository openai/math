module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.River
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter.Turn
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LoopDepth
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Loop.LoopChord

/-! # Stress chord comparisons -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite Topology

variable {i : Fin d}

lemma Workshop.chords [NeZero O.level]
    (w : Workshop W ct P Z B N ℓ m u)
    {n} (proper : H.Proper n)
    (axles : Axled B)
    (h : River H W ct ℓ u) :
    (glass B ct W ℓ).Chords (fun g => u g.site) m N := by
  let v := profile B ct W ℓ u m
  rintro x ⟨_,hx⟩ y ⟨_,hy⟩ t ht a ha b hb gap
  rw [mul_comm (a+b),← div_le_iff₀ (add_pos ha hb)]
  let k := (a*v x + b*v y)/(a+b)
  have g : k ≤ m := by
    apply (div_le_iff₀ (add_pos ha hb)).mpr
    rw [mul_comm m,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (w.stop _) ha.le)
      (mul_le_mul_of_nonneg_left (w.stop _) hb.le)
  by_contra! bad
  obtain ⟨A,bank,z,sees,low⟩ := w.rider_axis proper axles ht bad g
  obtain ⟨l,r,m,p,q,lo,hi,s,e,⟨L⟩,n,left,right,room⟩ :=
    loopBand F ha hb hx.nonneg hy.nonneg gap
  let u₀ i := L.track (z.val (A.wire.val i)) (n i)
  have size (i) (y : L.Spot) : ‖y (u₀ i)‖ ≤ Real.exp (-(t i + n i * L.pos y)) :=
    L.run (sees i) _ _
  obtain ⟨I,f,R,c⟩ := A.ride z w.world (J := L.toFount) u₀ _
    (fun i => by
      obtain ⟨k,pk,b⟩ := room i
      exact L.slim_small (L.center_track ..)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pk)) fun y =>
          (size i y).trans (Real.exp_le_exp.mpr (neg_le_neg (b _ (L.pos_mem y)))))
    (fun _ => L.slim_const _)
  have bound v₀ (j : I.Spot)
      (gap : ∀ i, v₀ i < t i + n i * (L.pull f).pos j) : v v₀ ≤ u (R.seat j).site := by
    refine w.rider_low bank (fun i => ?_)
    change ‖(R.seat j).val (A.wire.head le_rfl i)‖ ≤ _
    rw [(c j).2.1 i]
    exact (size i (j.comp f.map)).trans (Real.exp_le_exp.mpr (neg_le_neg (gap i).le))
  apply low.not_ge
  rw [← R.center]
  refine (div_le_iff₀ (add_pos ha hb)).mpr ?_
  rw [mul_comm _ (a+b)]
  exact (L.pull f).chord ha hb (lo.trans hi) s e (fun j => u (R.seat j).site) (h.flow R)
    (left.mono fun _ k j eq => bound x j (eq.symm ▸ k))
    (right.mono fun _ k j eq => bound y j (eq.symm ▸ k))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
