module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Actors
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auctioneer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soundings
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
# Free admission
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Tide

theorem premiere [CanvasLaw] [∀ [Serre.Available.{0}], Coast] [Salaire.Law]
    [∀ [Serre.Available.{0}], Bonanza] [DayActor] : Auctioneer where
  bare := by
    intro I _ _ f U p s t m σ re hi ss Z _ r act fee good _ badge
      c d uc ud x y e X Y a b u v ok
    have av := strait_avenue ss
    have plan := Bonanza.pair re ss act.live
    have lx := DayActor.ready x uc hi re.l
    have ry := DayActor.ready y ud hi re.r
    obtain ⟨_,cv,w⟩ := re.estate.total.exists_vol
    obtain ⟨g,great,cont⟩ := act.live
    have eq : auction r (fun q _ _ => fee q) X x.lens u Y y.lens v =
        auction r (fun q _ _ => g q) X x.lens u Y y.lens v := by
      unfold auction
      exact congrArg (Deal.mk _) (by
        funext i j
        have s := x.focus.mul_wave y.focus re.estate i j (lx.eye i) (ry.eye j)
        simpa only [one_mul] using revenue_rate (good.earns (ok i j).1 s)
          (great.earns (ok i j).1 s))
    rw [eq]
    refine activate
      (w := r.wage σ.Wide)
      (a := a) (b := b) (x := x.cashier) (y := y.cashier)
      (cost := fun _ _ => 0)
      re hi good act.switching badge lx ry
      (Salaire.Law.bare_pays re.estate.total great w)
      (elastic_free av cv cont)
      (captures_free re _ _ x y)
      (fun i j => ⟨(ok i j).1,(ok i j).2,(ok i j).1,rfl⟩)
      ?_ ?_ X Y u v
    · exact fun j => investigate av ry re.l re.r re.estate.graft plan.left act.kept.left true j
        (qualifies av lx ry u (fun i j => (ok i j).1) j)
    · exact fun i => investigate av.symm lx re.r re.l re.estate.graft.symm plan.right
        act.kept.right false i
        (qualifies av.symm ry lx v (fun j i => by rw [add_comm]; exact (ok i j).1) i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
