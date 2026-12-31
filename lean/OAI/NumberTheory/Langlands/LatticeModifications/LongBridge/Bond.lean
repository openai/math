module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! Pan bridge ABI.

The hypothesis refers only to data in a single wheel (through chambers,
at the apertures requested by the Rees bridge). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Peak Rees Supply Lab Wall

variable [Serre.Available.{0}]

class Bond : Prop where
  valid
    {I : Type} {B : Machine I} {p : Lamps B} (money : Wealth B)
    {r : Roster} {S : Shape r} {x y : Pod S B}
    {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A} {s : Scope μ Ω}
    {v : Council S B} (ci : v.st.U.CI)
    {d : WheelDial v.st.U p}
    {q : Duo x y (v.arena s.R)} {P : Register p s.R (v.arena s.R).Yaw}
    {b : Booth A d x y}
    {c : Clock} (time : c.Valid)
    (files : b.Files q P c) :
    b.Valid q P

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
