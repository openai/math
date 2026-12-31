module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted

/-!
# Seeing with amplification

For transporting **out of a horizontal year** (where the entire active layer is
an amplification), here is the information needed at each view of the *target*
year. We can read a passive quotient in the view; we can also do this with
a store battery hidden on the left. This formulation factors via a passive
system for the view. E.g. when seeing in a given window, take passive cuts
at that window.

Pointwise; no need to compare views of a year. In usage also request that the
map on store regions sends a distinguished seed bank into a distinguished one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open WireSys
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} (M : PackOn B K)
  {W : WireSys K} {a : Armor} {z : TFun K a.B.N} {v : a.View}

/-- Amplification of the specialization afforded by a view.
All systems in the active (section) orientation. -/
structure Shine (u : W.Spec ((a.port v).pull z).sys) where
  sys : WireSys K
  step : W.Spec sys
  amp : sys.Amplifier M ((a.port v).pull z).sys
  path {X} (p : W.pred X) : amp.base (step.sp p) = u.sp p
  ρ : S.Hom a.B.S
  dance : amp.Dances ρ (fun X => (a.ctrl v).storage (z X))

end OAI.NumberTheory.Langlands.LatticeModifications.Couture
