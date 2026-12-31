module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plaque
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Etching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageLeaf

/-! # Local recovery gives global unary lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

/-- Chart recovers its harmonic legs. -/
def Spot (U : Setup D P) (X : D.Test) (F : Panel K (K.ord n) X.base.unop)
    (m : Metering K) : Prop :=
  ∃ g, Plaque F m (U.dec X) (fun x => ∃ y : Γₘ U.family.O, y.app X = x) g

theorem Folio.composed [HaveOmega k] [Points.HeightAPI k] [NeZero n]
    {D' : Display k} {V : Setup D' P} {A : DisplayMap D D'}
    (f : Folio V U A X F m)
    (h : Spot V (A.obj X) F m) :
    Composed U X F m := by
  obtain ⟨g,hg⟩ := h
  choose x hx he using fun v => f.harmonic (hg.engraves v)
  let u : K.V n →ₗ[ℂ] Γₘ U.family.O := {
    toFun := x
    map_add' v w := Γₘ.chart_injective f.small.reaches (by
      change (x (v+w)).app X = (x v).app X + (x w).app X
      simp only [hx,map_add])
    map_smul' c v := Γₘ.chart_injective f.small.reaches (by
      change (x (c • v)).app X = c • (x v).app X
      simp only [hx,map_smul])
  }
  exact ⟨u,he⟩

theorem Printed.unary (p : Page U X F m) {l}
    (hp : Printed U X F m l) (h : Spot U X F m) :
    l.Unary := by
  obtain ⟨g,hg⟩ := h
  have he v : (l.forms v).app X = g v := p.rated.engraving (hp.inscribed v) (hg.engraves v)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v w hv
    exact hg.injective ((he v).symm.trans (by rw [hv,he]))
  · intro x
    obtain ⟨v,hv⟩ := hg.covers ⟨x,rfl⟩
    exact ⟨v, Γₘ.chart_injective p.reaches ((he v).trans hv)⟩
  · intro v
    rw [Deco.Family.globalSmall_iff p.reaches]
    simp only [he]
    exact hg.small v

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
