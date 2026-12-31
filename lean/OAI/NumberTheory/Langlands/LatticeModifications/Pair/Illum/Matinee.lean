module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Actors
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Salesman
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Inflow
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soundings
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Paid matinee
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Tide

theorem matinee [CanvasLaw] [∀ [Serre.Available.{0}], Coast] [Salaire.Law]
    [∀ [Serre.Available.{0}], Pot]
    [DayActor] [NightActor] [Metered] : Salesman where
  left := by
    intro I _ _ f U p s t m σ re hi ss Z _ r live sw _ badge τ k back fee earn cont
      c d uc ud x y e X Y l a b u v ok
    have av := strait_avenue ss
    have plan := Pot.plan re av live sw back
    have lx := NightActor.ready x uc hi re.l back
    have ry := DayActor.ready y ud hi re.r
    obtain ⟨_,g,cg⟩ := Metered.coupon (b := x) hi re.l back
    obtain ⟨_,good,_⟩ := live
    obtain ⟨_,cal,ct⟩ := re.xy.calories
    have : U.CI := ⟨_, re.age.choose_spec.1.decks.growing⟩
    refine activate
      (w := PaidPlan.wage m σ.Wide σ.left τ k r)
      (a := a) (b := b) (x := x.cashier) (y := y.cashier)
      (cost := fun d _ => d)
      re hi good sw badge lx ry
      (g.pays av cal re.leftPeeler good plan.seats earn.charges)
      (g.elastic av cg ct cont)
      (captures_left re _ _ e.toEcho σ x l y g)
      (fun i j => ⟨(ok i j).1.wide, (ok i j).2, (ok i j).1⟩)
      ?_ ?_ X Y u v
    · exact fun j => examine ry re.l re.r re.estate.graft plan earn true j
        (qualifies av lx ry u (fun i j => (ok i j).1.wide) j)
    · exact fun i => interview lx re.l re.r re.estate.graft plan earn false i
        (aims av lx ry v (fun i j => (ok i j).1) i)
  right := by
    intro I _ _ f U p s t m σ re hi ss Z _ r live sw _ badge τ k back fee earn cont
      c d uc ud x y e X Y l a b u v ok
    have av := (strait_avenue ss).symm
    have plan := Pot.plan re av live sw back
    have lx := DayActor.ready x uc hi re.l
    have ry := NightActor.ready y ud hi re.r back
    obtain ⟨_,g,cg⟩ := Metered.coupon (b := y) hi re.r back
    obtain ⟨_,good,_⟩ := live
    obtain ⟨_,cal,ct⟩ := re.xy.calories
    have : U.CI := ⟨_, re.age.choose_spec.1.decks.growing⟩
    refine activate
      (w := PaidPlan.wage m σ.Wide σ.right τ k r)
      (a := a) (b := b) (x := x.cashier) (y := y.cashier)
      (cost := fun _ d => d)
      re hi good sw badge lx ry
      (g.pays av cal re.rightPeeler good plan.seats earn.charges)
      (g.elastic av cg ct cont)
      (captures_right re _ _ e.toEcho σ x y l g)
      (fun i j => ⟨(ok i j).1.wide, (ok i j).2, (ok i j).1⟩)
      ?_ ?_ X Y u v
    · exact fun j => interview ry re.r re.l re.estate.graft.symm plan earn true j
        (aims av ry lx u (fun j i => by rw [add_comm]; exact (ok i j).1) j)
    · exact fun i => examine lx re.r re.l re.estate.graft.symm plan earn false i
        (qualifies av ry lx v (fun j i => by rw [add_comm]; exact (ok i j).1.wide) i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
