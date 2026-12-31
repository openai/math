module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.CanvasSign
public import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# Translation laws from parallelism
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

variable {ι : Type} [Fintype ι]
  {M : Type} [NormedAddCommGroup M]
  {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
  {D : Canvas ι M Y} {S : Vec ι → Prop}

private lemma Signed.parallel (h : D.Signed S) {e} (he : S e) :
    ∃ p : Y, (∀ v {x}, x ≠ 0 → ConeParallel (D.minus e) p (D.T v x)) ∧
             (∀ {f}, S f → ConeParallel (D.minus e) p (D.minus f)) := by
  obtain ⟨p,hp,hx,hf⟩ := h.sign e he
  have ho : ConeOpposite (D.minus e) p := by
    rw [ConeOpposite, ← dist_eq_zero, ← sq_eq_zero_iff, ← pairing_self, pairing_coneAdd_self,
      hp, hf _ he]
    ring
  exact ⟨p,fun v x hx' => ⟨ho, by rw [hx v x hx', add_neg_cancel]⟩,
    fun {f} hf' => ⟨ho, by rw [hf f hf', add_neg_cancel]⟩⟩

private lemma box {x y u v p q : Y}
    (ux : ConeParallel u p x) (uy : ConeParallel u p y)
    (vx : ConeParallel v q x) (vy : ConeParallel v q y) (vu : ConeParallel v q u) :
    coneAdd (coneAdd x u) (coneAdd y v) = coneAdd (coneAdd x y) (coneAdd u v) ∧
    pairing (coneAdd x u) (coneAdd y v) =
      pairing x y + pairing x v + pairing y u + pairing u v := by
  have hu := ux.flat uy
  constructor
  · rw [← ((vx.add vu).flat vy).assoc, hu.swap_right.assoc, coneAdd_comm u y, ← hu.assoc,
      ((vx.add vy).flat vu).assoc]
  · rw [pairing_comm, (vy.flat (vx.add vu)).swap_right.pairing_coneAdd,
      pairing_comm, hu.swap_right.pairing_coneAdd,
      pairing_comm v, vx.pairing_add vu, pairing_comm u y]
    ring

lemma Signed.laws (h : D.Signed S) : D.Laws S := by
  refine ⟨⟨h.neg, h.mixed, ?_⟩, ?_⟩
  · intro t t' s s' ht ht' hs hs' v w x y hx hy e f he hf
    obtain ⟨_,u,-⟩ := h.parallel he
    obtain ⟨_,v',vu⟩ := h.parallel hf
    rw [shift, shift, (box (((u v hx).smul t).smul_ends s) (((u w hy).smul t').smul_ends s)
        (((v' v hx).smul t).smul_ends s') (((v' w hy).smul t').smul_ends s')
        (((vu he).smul s).smul_ends s')).2,
      pairing_dilate _ _ ht, pairing_dilate_right _ _ ht',
      pairing_dilate _ _ ht, pairing_dilate_right _ _ hs',
      pairing_dilate _ _ ht', pairing_dilate_right _ _ hs,
      pairing_dilate _ _ hs, pairing_dilate_right _ _ hs']
    ring
  · intro v w x y hx hy e f he hf
    obtain ⟨_,u,-⟩ := h.parallel he
    obtain ⟨_,v',vu⟩ := h.parallel hf
    exact (box (u v hx) (u w hy) (v' v hx) (v' w hy) (vu he)).1

theorem translation : Translation := ⟨Signed.laws⟩

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
