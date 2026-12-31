module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Patch
public import OAI.NumberTheory.Langlands.StrictTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictPost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Mounting a padded wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G)

section
variable (m : TMap R S)

/-- Two ways of padding agree. -/
def knot (A Z : R.Bundle) :
    IsoA ((m.bundle A).tensor (m.bundle Z)).gen (m.bundle (A.tensor Z)).gen :=
  S.gen.iso (m.bundleT.mul A Z)

lemma knot_hom (A Z : R.Bundle) :
    (knot m A Z).hom = (m.gT.mul A.gen Z.gen).hom := m.mul_hom A Z

lemma knot_patch {A A' Z Z' : R.Bundle} (f : Mor A.gen A'.gen)
    (g : Mor Z.gen Z'.gen) :
    Patch (knot m A Z).hom (knot m A' Z').hom (m.g.map f ⊗ₐ m.g.map g)
      (m.g.map (f ⊗ₐ g)) := by
  rw [knot_hom,knot_hom]
  exact m.gT.mul_nat f g

end

variable {A Z : R.Bundle} {X : C}
    (i : IsoA (A.tensor Z).gen (F.bundle X).gen)

/-- Pad, knot and rig to target wire. -/
def rig :
    IsoA ((m.bundle A).tensor (m.bundle Z)).gen (G.bundle X).gen :=
  (knot m.toTMap A Z).trans ((m.g.iso i).trans (m.giso X))

lemma rig_strict (h : (A.tensor Z).StrictIso (F.bundle X) i) :
    ((m.bundle A).tensor (m.bundle Z)).StrictIso (G.bundle X) (rig m i) := by
  have u : Bundle.StrictIso _ _ (knot m.toTMap A Z) :=
    Bundle.strictIso_mapIso _ _ (S.obj.iso (m.bundleT.mul A Z))
  have v : (m.bundle (A.tensor Z)).StrictIso (m.bundle (F.bundle X)) (m.g.iso i) :=
    ⟨m.toMap.strict h.hom,m.toMap.strict h.inv⟩
  exact u.trans (v.trans (Bundle.strictIso_mapIso (m.bundle (F.bundle X)) (G.bundle X) (m.ciso X)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
