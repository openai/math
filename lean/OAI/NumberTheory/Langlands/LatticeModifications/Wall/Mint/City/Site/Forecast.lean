module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.ReportSample
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Mask
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Forecast theorem -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [C.Detects]

open Node

namespace Site

variable {s n α} (h : i.w.Voucher s n α)

include h

lemma blank [EmptyK R.k] {z : i.Q.Pixel} (hz : Disjoint z.set i.view.cap) :
    Battalion.Predict i s z.set 0 := by
  obtain ⟨x,m,_⟩ := h.witness
  intro d P hP
  let t := z ⊓ i.healthy.pixel d
  have mt := entry m hP (z:=t) (fun _ g => g.2)
  rw [EmptyK.vanish _ _ ((i.far t).kPull x)] at mt
  · rw [sub_zero]
    exact Detects.detect mt
  · exact Set.eq_empty_iff_forall_notMem.mpr fun p =>
      Set.disjoint_left.mp hz (t.mem p).1

variable [EAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k]
    [Dulling R.k]

private lemma of_link {D : Node.Tower R.k A} (t : D.Warm) {f} (b : D.Bundle T f)
    {z : i.Q.Pixel} {u} {r : GD.Map z.gd (D.obj i.age).gd u}
    (link : Nonempty (GD.Transform (r.trans (f i.age).map) (z.map.trans i.w.map)))
    {P} (a : ∀ g, Sample (Y:=i.spot z) ⟨u,r,g⟩ (i.Q.value z) n ((f i.age).pull α) P) :
    Battalion.Predict i s z.set P := by
  have g : ptMap u ⁻¹' (D.obj i.age).cap ⊆ (i.spot z).cap := by
    rw [← b.strict i.age]
    intro x hx
    rw [Set.mem_preimage,Set.mem_preimage,← ptMap_comp, ← Set.mem_preimage,
      link.some.preimage i.X.stable,Set.mem_preimage,ptMap_comp] at hx
    exact hx
  exact predict_sample b t (u:=⟨u,r,g⟩) link h (a g)

lemma forecast [Orientation R.k] [SampleAPI R.k] [EmptyK R.k] :
    C.Forecast i.2 s n α where
  blank := blank h
  paint t _ b _ _ _ _ e _ _ _ link inside _ meas := of_link h t b link
    (fun _ => SampleAPI.paint _ e inside meas)
  run t _ b _ _ _ _ _ e _ _ _ link inside _ meas _ factor := of_link h t b link
    (fun _ => SampleAPI.imprint _ e inside meas factor)

end Site
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
