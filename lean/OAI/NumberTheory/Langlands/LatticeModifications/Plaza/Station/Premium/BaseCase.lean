module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prix.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeOrigin.Origin

/-!
# Same palette
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Filigree
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable {H} {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R]

lemma Premium.inner [ChartChow H.R.k] (h : H.Premium D r C) : H.Inner D H.F H.K :=
  ⟨by rfl, Finset.subset_union_right.trans h.apt.pal.1, (h.toSite.gate_side true).1,
    h.toSite.range_a.2, h.basisX⟩

variable [HaveLocale] [W.Installed] [Payroll W]

variable [ChartChow H.R.k] [WTBasicAPI H.R]

/-- The slim price using the actual X palette also as the rich palette. -/
theorem Premium.prix_price
    (h : H.Premium D r C)
    {c} (pr : Prix W r c D) (po : PrizeOrigin W r c D)
    {X} (clear : H.Clear D r true X)
    {d κ} (top : H.Top c d κ)
    {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    (far : b.Far w) (mode : Seal.Mode) :
    H.prix H.F mode X b w d κ = H.price mode X b w d κ := by
  obtain ⟨u,lift⟩ : ∃ u, (H.p.gauge (beta H.g) H.F).Lifts u :=
    Classical.axiomOfChoice (fun t => h.basisX.surj (beta H.g) (Regalia.kronecker t))
  have slim := pr.win h.toSite h.festival h.inner (.self ..) clear top far
    (Regalia.sasque_of_lifts _ lift) mode
  simpa only [one_smul] using
    (slim.origin 1).unique (po.origin h clear top far mode 1 lift)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
