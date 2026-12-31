module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Smaller

/-!
# Paying on smaller subbranch support

Wrapper to see the hypotheses coming together, and that we can
start with literally any WK representative on the indicated palette.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory
open Subpacket Lightbox Mint WT WT.Ensemble

namespace Mint.Underlay

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {A : Type} [Preorder A] {T : Node.Tower k A} {a : A}
  {X : Space k} {G : GD X} {s : Set X.Pt}
  {f : (T.obj a).space ⟶ X} {u : GD.Map (T.obj a).gd G f}
  {y : EO G s} {α : (T.obj a).E}
  (b : Underlay T a α u y)

abbrev node : Node k :=
  ⟨_,_,_,b.support.closed,b.support.stable⟩

def arrow : (T.obj a).Map b.node :=
  ⟨_,u,b.smaller⟩

end Mint.Underlay

namespace WT.Ensemble

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Orientation R.k]
  [ReelBase R] [ReelLegend R]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [TrayAPI R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
  {i : R.I} {a l : ℕ}

open Classical in
/-- Billing in grade j, for every operation on W at q.
Height condition `Bright` in proof; here the conclusion. -/
def Cover (j : ℕ) (high : A.floor ≤ l) (q : Years S a l)
    (W : Subbranch (hanging (q.2.1.height i))) : Prop :=
  let L := q.2.1.height i
  Nonempty (palette.Wrap (mark L)) ∧
  ∀ w, Nonempty (W.Mask w) ∧
  ∀ (m : W.Mask w) (x : Op W.proj),
     (∃ b, interpret L b = W.enlarge x) ∧
     (∃ z : Micro L W, EO.op z = m.wrap.focus x) ∧
     ∀ b, interpret L b = W.enlarge x →
     ∀ z : Micro L W, EO.op z = m.wrap.focus x →
       (∃ y, EO.charge y = z) ∧
       ∃ h : Underlay (reelAt S i a l) q (print q.2.1 i b)
              ((displayMap q.2.1 i).trans m.equivariant.map) z,
         ∀ y : h.node.K, EO.part j (EO.charge y) = EO.part j z →
           ∃ q', ∃ en : q ≤ q', ∃ c,
           ∃ r : (daily A d i (actual high q')).Recipe j (print q'.2.1 i b) c,
             Paid r (amount A d j Ray.exp b Finset.univ) ∧
             (r.frame.backedBy (((reelAt S i a l).step en).trans h.arrow)).Matches r.script j y

open Classical in
theorem cover [EAPI R.k] (j : ℕ) (high : A.floor ≤ l) (bright : S.Bright l)
    (q : Years S a l)
    (W : Subbranch (hanging (q.2.1.height i)))
    (b : Speaks (q.2.1.height i)) (d0 : Shows (q.2.1.height i))
    (f : Masked (q.2.1.height i) W)
    (u : Underprint i q)
    (k : Function.Surjective (EO.charge : _ →ₗ[ℚ] Micro (q.2.1.height i) W))
    (p : ∀ b : Bundle S i a, Measures A d j Ray.exp b Finset.univ) :
    Cover A d j high q W := by
  refine ⟨d0.wrap, fun w => ⟨f.mask w, fun m x =>
    ⟨b.bijective.2 _, f.bijective.2 _, ?_⟩⟩⟩
  intro v ev z ez
  have h := (u w W x v ev).2 m z ez
  refine ⟨k _,h,?_⟩
  intro y ey
  have eo : EO.part j (h.arrow.pull (EO.charge y)) = EO.part j (print q.2.1 i v) :=
    calc _ = h.arrow.pull (EO.part j (EO.charge y)) := (Node.Map.pull_part ..).symm
         _ = h.arrow.pull (EO.part j z) := congrArg _ ey
         _ = EO.part j (h.arrow.pull z) := Node.Map.pull_part ..
         _ = _ := congrArg _ h.agrees
  obtain ⟨q',en,c,r,y⟩ := (p v).warrant high bright q h.arrow y eo
  exact ⟨q',en,c,r,(p v).paid r,y⟩

end WT.Ensemble
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
