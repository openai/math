/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.Square.Yard.Base
public import OAI.NumberTheory.RankCircuits.Square.Budget
public import OAI.NumberTheory.RankCircuits.Square.WC.Pi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard.Back

variable {I : NSA.Obj.{0}} [z.G.Small I] {W : I → z.sigX.Wire}

theorem height_pi (U : ∀ i, z.C.Zone (W i))
    (hw : Legal W := by legal) (hu : Legal U := by legal) :
    z.height (Zone.pi U) = Scale.sum fun i => z.height (U i) :=
  z.Q.ht_pi U

theorem red_pi (U : ∀ i, z.C.Zone (W i))
    (hw : Legal W := by legal) (hu : Legal U := by legal) :
    z.red₂ p (Zone.pi U) = Zone.pi fun i => z.red₂ p (U i) :=
  z.Q.red_pi _ U

variable [z.r.Small I]
  {A : I → z.C.Obj} {A' : I → HPrime → z.H.Obj}
  (α : ∀ i, Back z (A i) (A' i))

abbrev pi (hA : Legal A) (hA' : Legal A') (hα : Legal α) :
    Back z (Πₕ i, A i) (fun p => Πₕ i, A' i p) where
  wire := Knobs.pi (fun i => (α i).wire)
  cold := Stage.pi (fun i => (α i).cold)
  hot p := Stage.pi (fun i => (α i).hot p)
  legal_out := by legal
  legal_hot' := by legal
  good := Stage.good_pi _ (fun i => (α i).good)
  good_hot hp := Stage.good_pi _ (fun i => (α i).good_hot hp)
  size := by
    rw [dim_pi A]
    refine budget_sum (G := z.G) (I := I) (g := z.r) (f := fun i => (A i).dim) ?_
    exact fun i => (α i).size
  cost := by
    simp (disch := licit) only [Stage.pi_bot,height_pi]
    refine budget_sum (G := z.G) (I := I) (g := z.r)
      (f := fun i => z.height ((α i).cold.pull ⊥)) ?_
    exact fun i => (α i).cost
  flat := by
    simp (disch := licit) [Stage.pi_top,height_pi,flat]
  bot hp := by
    simp (disch := licit) only [Stage.pi_bot,red_pi,fun i => (α i).bot hp]
  top hp := by
    simp (disch := licit) only [Stage.pi_top,red_pi,fun i => (α i).top hp]

@[legal] theorem legal_pi : Legal (@pi z) := by unfold pi; legal

instance : z.yard.HasPi where
  pi' := pi
  legal_pi' := legal_pi
  arrow_eval' α hA hA' hα i :=
    ⟨_, Stage.maps_eval (fun j => (α j).cold) i,
      fun _ => Stage.maps_eval (fun j => (α j).hot _) i⟩
  arrow_single' α hA hA' hα i :=
    ⟨_, Stage.maps_single (fun j => (α j).cold) i,
      fun _ => Stage.maps_single (fun j => (α j).hot _) i⟩

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
