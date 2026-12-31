module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralClosure
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.BlochKato.EquivariantFormula

/-!
# Comparison of stationary and Selmer towers

Paper 9 bk:harmonic.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open BlochKato

open scoped ED.Standard Period.Canonical LocalWD.Canonical
attribute [local instance] _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

public theorem harmonicComparison
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (hX : X.Geometric) (hw : X.HasWeight ι (-1)) :
    HarmonicComparison
      (ZF.gal T.K e).toMonoidHom (ZF.gal_surjective T.K e)
      (T.heightRep.resTime (KF T.K e)).rep
      X ι (centralParam T.K e ι X).rep := by
  have := T.centralInput
  exact (CentralInput.harmonic (H := T.heightRep) e hX hw).of_genuine (ZF.gal_surjective T.K e) hX hw
    (fun h => (artinBasics h).admissible) artinOrder.tower_genuine

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
