module

public import OAI.NumberTheory.ShaFiniteness.Activation.Account
public import OAI.NumberTheory.ShaFiniteness.Activation.SceneSite
public import OAI.NumberTheory.ShaFiniteness.Activation.Screen
public import OAI.NumberTheory.ShaFiniteness.Activation.Route
public import OAI.NumberTheory.ShaFiniteness.Switches
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.FS.MaskDef

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory Param
open scoped BigOperators

namespace Activation

abbrev window : Set ℝ := Set.Ioc (-(2*C0)) (2*C0)

namespace Scene

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

structure Test (J : c.Flag) : Prop where
  simple : Simple J
  cap : InCap (-(2*C0)) (2*C0) J
  mask (t) : c.S.Mask c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (cut J t))
    ≤ scale c.q * u.X ^ 51

/-- Target of the switched flag on an event. -/
def targetFlag (sh : c.M → u.Γ) (J₀ : c.Flag) :=
  c.P.route (fun _ => c.l.shift sh) J₀

def Tracks (J₀ : c.Flag) (s : Switch d.arena c.M) (J : c.Flag) : Prop :=
  ∀ ev sh, s.Realizes ev sh c.tag →
    (𝔼 w ∈ ev, dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2)
      ≤ scale c.q * u.P / u.L ^ (0.01:ℝ)

def Active : Prop :=
  ∃ J₀, c.Test J₀ ∧
    scale c.q / 1e8 ≤ pair J₀ (c.showFlag c.signal) ∧
    ∀ s, ∃ J, c.Test J ∧ c.Tracks J₀ s J

end Scene
end Activation

class ActivationTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate (E : Geo) : ∀ᶠ u in large, ∀ d : ActData E u,
    ∃ ac : Account d, ∀ c : Activation.Scene d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

end OAI.NumberTheory.ShaFiniteness
