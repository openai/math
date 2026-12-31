module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GLiftMarkers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe
public import OAI.NumberTheory.Langlands.LMS.Solar.Ticks
public import OAI.NumberTheory.Langlands.EN.CapDefs

/-!
# Zero charge on fixed-graph pieces

With an input reference padded with zero on the output.
A lower cap of zero means shear can be used without changing
this reference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith EN

class GraphZeroAPI : Prop where
  ticks_graph_zero {R : Arith} [HaveSys] [R.Coherent]
    {N : Sky finiteKit R} (G : GLift N) (L : LMS R.B) (s : R.generic.Solar L)
    {H : Geo finiteKit} [Control H]
    (P : Print H L (G.regs 1).toSGFun 1)
    (D E : ALab finiteKit) (a : D →+ E) (q : State H D.lab)
    (hq : Low D (.id _) q 0)
    (X : Row R.B) {ι : Type} (u : ι → X.bdl.Cut) (t : ι → ℝ) :
    s.ticks _ (L.mul (0 : L X) (P (q ⊗ₑ (0 : State H E.lab))))
      (⨆ i, (u i).tensor (((markers G).mark (graph D E a)).ge (t i))) = 0

export GraphZeroAPI (ticks_graph_zero)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
