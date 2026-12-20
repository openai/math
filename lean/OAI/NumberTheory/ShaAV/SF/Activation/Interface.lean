module

public import OAI.NumberTheory.ShaAV.SF.Activation.Account
public import OAI.NumberTheory.ShaAV.SF.Activation.SceneSite
public import OAI.NumberTheory.ShaAV.SF.Activation.Screen
public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Activation.Interface

/- Modified from ShaFiniteness.Activation.Interface; see also credits in ShaFiniteness. -/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory ParamV
open scoped BigOperators

namespace Activation

namespace SceneV

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

structure Test (J : c.Flag) : Prop where
  simple : Simple J
  cap : InCap (-(2*C0)) (2*C0) J
  mask (t) : c.S.Mask c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (cut J t))
    ≤ scale c.q * u.X ^ 51

/-- Target of the switched flag on an event. -/
def targetFlag (sh : c.M → u.Γ) (J₀ : c.Flag) :=
  c.P.route (fun _ => c.l.shift sh) J₀

def Tracks (J₀ : c.Flag) (s : SwitchV d.arena c.M) (J : c.Flag) : Prop :=
  ∀ ev sh, s.Realizes ev sh c.tag →
    (𝔼 w ∈ ev, dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2)
      ≤ scale c.q * u.P / u.L ^ (0.01:ℝ)

/-- An active scene. Note the order of quantifiers: the same base
flag for all switches, and a single test for a switch tracks all
realized shifts. -/
def Active : Prop :=
  ∃ J₀, c.Test J₀ ∧
    scale c.q / (u.Y : ℝ) ^ 3 ≤ pair J₀ (c.showFlag c.signal) ∧
    ∀ s, ∃ J, c.Test J ∧ c.Tracks J₀ s J

end SceneV
end Activation

class ActivationTheoryV [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate {u : ParamV} (d : ActDataV u) (kit : Jets.MatrixKitV d) :
    ∃ ac : AccountV d, ∀ c : Activation.SceneV d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

end OAI.NumberTheory.ShaFiniteness
