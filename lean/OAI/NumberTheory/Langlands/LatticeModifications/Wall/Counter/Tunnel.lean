module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Refine
public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # Roof witnessing price transport -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
open AG Space _root_.CategoryTheory

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {σ τ : Type} [Finite σ] {P : Counter S σ} {Q : Counter T τ}

structure Tunnel (f : P.Map Q)
    (r : GD.Roof Q.M.special.gd P.M.special.gd) : Prop where
  zar : ZarSurj r.src
  nonneg {w} : 0 ≤ w → 0 ≤ f.wd w
  rational {d} : RealCoeff.Rational d → RealCoeff.Rational (f.fee d)
  eff {d} : VDivR.Eff d → VDivR.Eff (f.fee d)
  scalar : ∃ c : ℚ, 0 < c ∧ f.fee (VDivR.scalar _) = c • VDivR.scalar _
  supp {d} : VDivR.Eff d →
    ptMap r.src ⁻¹' Q.M.supp (f.fee d) = ptMap r.tgt ⁻¹' P.M.supp d
  cl (d) : EPicR.pull r.forget (Q.M.cl (f.fee d)) = EPicR.pull r.map (P.M.cl d)
  hor (w) : EPicR.pull r.forget (Q.L (f.wd w)) = EPicR.pull r.map (P.L w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG

class TunnelAPI (G : Ground) : Prop where
  good {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
      {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
      {σ τ : Type} [Finite σ] {P : Counter S σ} {Q : Counter T τ}
      {f : P.Map Q} {r}
      (h : f.Tunnel r) (sees : Q.M.Sees) : f.Good

alias Map.Tunnel.good := TunnelAPI.good

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
