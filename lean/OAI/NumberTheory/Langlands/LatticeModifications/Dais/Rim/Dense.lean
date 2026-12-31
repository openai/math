module
public import OAI.NumberTheory.Langlands.LatticeModifications.DaisRim

/-!
# Dense shifts for clearance suffice

An input observation towards deploying for Exchange on supported states (Paper 4).
In the setting of Dais, if we can clear at shifted fans for offsets arbitrarily
near a target offset, then we can clear even at the target, given a pledge there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dais.Rim
set_option autoImplicit false
open ArithmeticIntersections Arith Supply Wall Filter
open scoped _root_.Topology

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}

theorem buys_dense (h : Rim W D r c) (site : H.Site D r)
    {v : S.FanMap} {a : Offset S.n k} {b : Bool}
    (samples : ∃ᶠ a' in 𝓝 a, ∃ w, v.ShiftsTo w a' ∧ ∃ o, H.Clear D r b ⟨w, o⟩)
    {w : S.FanMap} (shift : v.ShiftsTo w a) (pledged : H.Pledged D b w) :
    ∃ o, H.Clear D r b ⟨w, o⟩ := by
  apply h.buys_roving site shift pledged
  have f := h.sage.frond H.p.toDonor
  -- We need cofinally many such assay parameters: can even take from one sample!
  obtain ⟨_, w₀, _, c₀⟩ := samples.exists
  have start : H.Raw D b w₀ := h.raw c₀
  intro ε ep l u hp lt n
  obtain ⟨x, z, high, lo, hi, live, _⟩ := start ε ep l u hp lt n
  -- Every sample clearance in fact buys this very assay.
  refine ⟨x, z, high, lo, hi, live, samples.mono ?_⟩
  rintro _ ⟨w', sh, cw⟩
  exact ⟨_, sh, f.probe cw live (hp.trans_lt lo) ep⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dais.Rim
