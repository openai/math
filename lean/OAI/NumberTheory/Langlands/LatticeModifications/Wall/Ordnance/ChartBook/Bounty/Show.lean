module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Pan
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleTravel

/-!
# A horizontal wage as a movie

The `scaleGloss` argument for cinemas (`ScaleTravel`) also works
directly on matinees supplied by literal wage reckoning.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
open Lab _root_.Filter _root_.Topology Euler Film
open scoped CoeffNorm

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]
  {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {V : Venue (orthant σ)} {W : Venue (orthant τ)}

def play (p : b.Bounty V) (D : ℕ) (X : V.C.Obj) : Matinee b where
  dim := D
  wage l := b.scaleGloss l (p.stamp X)
  mass z := (V.P.fare z X).m

theorem PaysToward.pan {r : A.Call → B.Call → Prop}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)} {k : ℝ}
    {p : b.Bounty V} {q : c.Bounty W}
    {X Y} (w : p.PaysToward r f q k X Y) {d d'}
    (h : (p.play d X).Valid) (g : ∀ y, (q.play d' y).Valid) :
    Matinee.Pan r f k (p.play d X) (fun n => q.play d' (Y n)) := by
  intro a _ _ si sj i j s e
  refine via_rune (D := d') (fun _ => (watch_degree ..).trans (Film.degree _ _)) (fun l => ?_)
  rw [map_smul,h.reflects si (i.eligible e)]
  have t := w i j (show a.q.dir.Eligible (a.q.dir.scaleGloss l s)
      from e.scaleGloss a.healthy.valid l)
  rw [i.pass.scaleGloss,j.pass.scaleGloss,Route.ofRat_id,
    show l.map (Route.id _).vec = l from List.map_id l] at t
  refine t.congr fun n => ?_
  rw [runeAt_watch,map_zero]
  exact ((g (Y n)).reflects sj (j.eligible e) (l.map (Route.ofRat f).vec)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
