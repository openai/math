module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Zoom

/-! One-controller panel transmission ABI.

Availability to be discharged separately. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable [Serre.Available.{0}]

class Shield : Prop where
  one
    {I : Type} {g : PIT.Fog I} {d : Dial g} (ci : g.U.CI)
    {A : Type} [GeneralizedBooleanAlgebra A]
    {μ : A → ℝ} {Ω : A} {s : Scope μ Ω}
    {c : Clock} (time : c.Valid)
    {j : ℚ} (aperture : 0 < j)
    {q : ℕ → Pane.Grid} (grid : c.Timed j q)
    {k : s.R.Pick} {ε : ℝ} (nonneg : 0 ≤ ε)
    {ι : Type} [Fintype ι]
    {a : ι → Chamber s d} {z : Chamber s d}
    (f : ∀ i, Mor (a i).Y z.Y)
    (lit : ∀ i, ∀ r ∈ Set.Ioc 0 j, (a i).Lit c r)
    (zlit : ∀ r ∈ Set.Ioc 0 j, z.Lit c r)
    (plays : ∀ i, (a i).prism.PickPlays c s j k)
    (zplays : z.prism.PickPlays c s j k)
    (sends : ∀ i, ∀ r ∈ Set.Ioc 0 j, (a i).Sends z r (f i))
    (fills : Chamber.Fills a z j k f)
    (sources : ∀ i, (a i).prism.PickGap s q k ε)
    (start : ∃ H, z.prism.PickGap s q k H) :
    z.prism.PickGap s q k ε

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
