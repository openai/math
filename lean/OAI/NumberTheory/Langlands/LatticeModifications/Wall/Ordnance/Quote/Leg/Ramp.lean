module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Boxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance
open Film Lab

variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {x : A.Quote σ} {y : B.Quote τ}
    {z : σ → ℝ} {e m a : ℝ}

theorem Quote.Leg.route_box (k : x.Leg y r f)
    {Z u L}
    (p : Box x.q.dir.cone (x.q.dir.old.vec z) e Z u L m a) :
    Box y.q.dir.cone (y.q.dir.old.vec (rx f z)) e (k.hom.route Z)
      (k.hom.route.lin u) (L.map k.hom.route.vec) m a := by
  have := p.map k.pass.finance k.pass.at_zero
  rwa [← Route.comp_vec, k.pass.through, Route.comp_vec, Route.ofRat_vec] at this

theorem Quote.Leg.width_box (k : x.Leg y r f)
    {Z u L}
    (p : Box (orthant σ) z e Z u L m a) :
    let g := y.q.dir.old.comp (.ofRat f)
    Box y.q.dir.cone (y.q.dir.old.vec (rx f z)) e (g Z)
      (g.lin u) (L.map g.vec) m a := by
  have v := y.healthy.valid
  have := p.map (v.safe.comp k.pass.safe) (by rw [Route.comp_apply,k.pass.zero,v.zero])
  rwa [Route.comp_vec, Route.ofRat_vec] at this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
