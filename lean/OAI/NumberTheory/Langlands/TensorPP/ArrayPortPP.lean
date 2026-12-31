module

public import OAI.NumberTheory.Langlands.TensorPP.PortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.ArrayPort
import OAI.NumberTheory.Langlands.PP.IsoMore

/-! # Ports on array predicate systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open ArithmeticIntersections.Packet

variable {C : Ac.{0}} [Tensor C] [QLinear C] {S : PP C} (T : TensorPP S.toRawPP)
  (F G : AF Mat C)

/-- A port on the base coordinate acts as a PP homomorphism on the array. -/
def arrayPort (p : Port (F Mat.one) (G Mat.one)) :
    (S.pull F).Hom (S.pull G) where
  app {a} := T.port (Mat.liftPort F G p a)
  app_top := T.port_top _
  app_bot := T.port_bot _
  app_sup := T.port_sup _
  app_inf := T.port_inf _
  app_map {a b} f x := by
    change T.port _ (S.map _ x) = S.map (G.map f) _
    induction p with | mk Z e =>
    rw [Mat.liftPort_mk, port_mk, T.cyl_map]
    exact S.map_hom_map _ _ (Mat.liftRight_nat F G e f) _
  app_pre {a b} f x := by
    change T.port _ (S.pre _ x) = S.pre (G.map f) _
    induction p with | mk Z e =>
    rw [Mat.liftPort_mk, port_mk, T.cyl_pre]
    exact S.map_hom_pre _ _ (Mat.liftRight_nat F G e f) _

end OAI.NumberTheory.Langlands.TensorPP
