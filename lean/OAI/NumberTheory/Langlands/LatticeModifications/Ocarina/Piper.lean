module

public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Translocation
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent

/-! # Actor-equipped lamps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {B : Bench}

structure Piper (p : Lamp B) (k : AF N B.N) where
  law : k.Monoidal
  weight (a) : B.rank (k a) = len N a
  rote : p.eye.active.Rote law.promote
  w : p.eye.Power
  depth : p.Compatible p.τ
  roof (X : p.C) : ∃ Y, ∃ f : Mor (p.eval Y) X, f.Epic

namespace Piper

variable {p : Lamp B} {k : AF N B.N} (g : Piper p k)

include g

theorem spans (X : p.C) : ∃ Y, Nonempty (Sq (p.eval Y) X) := by
  obtain ⟨Y,f,h⟩ := g.roof X
  exact ⟨Y,⟨.epi f h⟩⟩

abbrev zoom := g.w.zoom g.spans

theorem depth_wire (X Y) :
    (g.w.T.right Y).map (p.τ.app (p.eval X)) = p.τ.app _ := by
  apply (g.w.m.move X Y).hom_monic.cancel.mp
  rw [g.w.wr,← g.depth]
  exact p.τ.natural _

theorem depth_pow (Y X) :
    (g.w.T.right Y).map (p.film.depth X) = p.film.depth _ := by
  obtain ⟨Z,f,h⟩ := g.roof X
  apply ((g.w.scales Y).exact.map_epic h).cancel.mp
  rw [← AF.map_seq,p.film.natural,AF.map_seq,p.film.natural]
  exact congrArg (· ≫ₐ _) (g.depth_wire Z Y)

def motor : Motor p.film N where
  t := g.w.T.restrict g.law.promote
  coherent := (g.w.coherent g.spans).restrict _
  depth a X := by rw [ActionA.restrict_right_map]; exact g.depth_pow (k a) X
  scales a := by
    rw [← g.weight]
    refine ⟨?_,(g.w.scales (k a)).len_mul,(g.w.scales (k a)).nonneg⟩
    intro _ _ _ _ _ h
    rw [ActionA.restrict_right_map,ActionA.restrict_right_map]
    exact (g.w.scales (k a)).exact h

theorem motor_map (a : N) {X Y} (f : Mor X Y) :
    (g.motor.t.right a).map f = (g.w.T.right (k a)).map f :=
  g.w.T.restrict_right_map g.law.promote a f

end Piper
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
