module

public import OAI.NumberTheory.Langlands.Low.Road
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.Active.Plucks.Pluck
import OAI.NumberTheory.Langlands.Porthole.RoteAmp
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Admissibility transfers to deployments -/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

section

variable {A B : Ac.{0}} [Tensor A] [Tensor B]
  (F : TFun A (FB C)) {d : ℝ} (hd : 0 < d)

public theorem port_wr {x y : A} (f : Mor (eval F d x) (eval F d y)) (z : A) :
    ((eval F d).mul x z).hom ≫ₐ (port F hd).active.wr f z =
      f ▷ₐ eval F d z ≫ₐ ((eval F d).mul y z).hom :=
  (gadget F hd).mul_wr ..

private theorem pluck (k : TFun B A) :
    (port F hd).active.Plucks k (port (k.seq F) hd).active := by
  have h (x z) : ((eval F d).mul (k x) (k z)).hom ≫ₐ (eval F d).map (k.mul x z).hom =
      ((eval (k.seq F) d).mul x z).hom := rfl
  intro x y f z
  apply ((eval F d).mul (k x) (k z)).hom_epic.cancel.mp
  rw [raₐ% port_wr, raₐ% h, h, port_wr]
  rfl

end

variable {K N : Ac.{0}} [Tensor K] [Abel K] [Measured K] [Tensor N]
  {I : Type} {U : UFrame I} {s : SpoolData K}
  {G : TFun (U.spool fun _ => s) (FB C)}
  {S : Store.{0}} {D : ChartBook S}
  {P : PackOn D N} {J : TFun N K}
  [Wires.ExtensionKit.{0,0}]

public theorem Deployment.rote
    (g : Deployment U s G P J)
    {d} (hd : 0 < d)
    (h : (port G hd).active.Rote (U.spoolDiagonal _)) :
    (g.L.B.R.port hd).active.Rote g.L.enter := by
  rw [← g.diagonal]
  obtain ⟨_,_,_,v,hv⟩ := g.wide hd
  apply Porthole.amplify_rote (port g.L.F hd) (g.L.B.R.port hd) rfl v hv
  refine Active.Plucks.extendRote (pluck g.L.F hd g.adapter) g.surj ?_
  rw [← g.along] at h
  exact h

end OAI.NumberTheory.Langlands.Low
