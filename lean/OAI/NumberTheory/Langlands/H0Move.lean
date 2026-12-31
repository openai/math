module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.TMove
public import OAI.NumberTheory.Langlands.ActionA.ModData.Via
public import OAI.NumberTheory.Langlands.Performance
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Amplification compatibility on zeroth cohomology -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {A : Ac.{0}} [Tensor A]

lemma DG.Performance.exact {D : DGCat.{0}} [Stable D] (p : Performance D A) (a) :
    TriCat.Exact (p.action.right a).untri := by
  have h {x y : D.triCat} (f : Quiver.Hom x y) :
      (p.action.right a).untri.map f = (p.actor a).h.map f :=
    p.actor_map a (D.triCat.packMor f)
  intro _ _ _ _ _ k
  rw [h,h]
  exact (p.actor a).exact k

namespace LatticeModifications.Mint.Tails

variable {H : Heart} {Y : Mint H} (y : Y.Tails)
include y

lemma full : Y.rise.Full :=
  y.equiv.full.seq (fun _ _ f => ⟨.heart f.untri,rfl⟩)

lemma faithful : Y.rise.Faithful :=
  y.equiv.faithful.seq (fun _ _ _ _ h => h)

def paidLift : AI (AF.id _) (Y.pay.seq Y.lift) := by
  rw [y.paid]
  exact y.equiv.equiv.counit.symm

def inCore : AI (Y.metal.price.core (-1/2)) (Y.H0.seq Y.rise) :=
  (y.paidLift.pre (Y.metal.price.coh _)).post (Y.metal.price.heartIncl _)

lemma moveH0 {T : ActionA H.C A} {p : DG.Performance Y.metal.C A} {w : A → ℝ}
    (f : ∀ a, Y.metal.price.Factor Y.metal.price (fun X => p.action X a) (w a))
    (m : Nonempty (T.ModData p.action Y.rise)) :
    Nonempty (p.action.ModData T Y.H0) := by
  have k (a) : Y.metal.price.TExact (-1/2) Y.metal.price.toCuts (-1/2)
      (p.action.right a).untri :=
    ⟨p.exact a, fun _ h => ⟨(f a).high h.1,(f a).low h.2⟩⟩
  exact ⟨((Cuts.coreMove k).via y.inCore).back m.some y.full y.faithful⟩

end LatticeModifications.Mint.Tails
end OAI.NumberTheory.Langlands
