module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Rate
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Spend
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Slip
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Payoff

/-!
# The smooth scalar estimate from absence of winning cards

Numerical argument. In particular no
prime-counting or prime-distribution input is used here. Instead a
violation would give a forbidden card with the same edge weights.

* `Tune`, `Scene`: choose growth exponents, tape widths, cell modulus,
  rank-walk parameters at depth scale T.
* `Horizon`: elementary growth estimates; for uniformity one can
  work along arbitrary families indexed by examples, with T → ∞.
* `Meter`, `Spend`: ticket and walk costs. Budget strict thanks to
  one saved slot of rate approximately β.
* `Slip`: low-edge size and near-integrality estimates.
* `Crux`, `Quote`, `Payoff`: signed largest Taylor signal, readout,
  rounding. Special slot selected by the signal accounts for the
  slot saving.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem Scene.estimate (x : Scene E K)
    (cross : ∃ C, 0 ≤ C ∧ Tile.Cross.{0} C)
    (absent : Absence) :
    ∀ᶠ T in atTop, ∀ s, FullWindow x.μ T s →
      ∀ i j, |statistic x.t T s (x.φ T) i j| ≤ exp ((x.α-1/2+x.σ)*T) := by
  let := x.rank
  obtain ⟨A,hA⟩ := exists_gt x.cost
  obtain ⟨B,hB,h⟩ := exists_between x.P.margin
  obtain ⟨ε,hε,bans⟩ := absent x.c x.R x.P.k A B x.P.weight
    (by simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] using h)
  have banned := bans x.staff.bad x.staff.L₀ x.P.η x.μ 2 x.staff.finite
    x.P.η_pos x.η_lt x.μ_pos
  filter_upwards [banned, eventually_gt_atTop 0, x.ticket hA hB hε cross, x.level,
    x.shallow, x.budget hε, x.wins] with T ban hp ticket level shallow budget wins
  intro s hs i j
  by_contra! hi
  let c : x.Crux T := ⟨s,hs,i,j,hi⟩
  obtain ⟨L,le,allowed,bridge⟩ := level
  exact ban T⁻¹ x.staff.χ x.t {
    a := x.a T
    b := x.b T
    n := x.n T
    N := x.N T
    mod_pos := (x.modulus_pos T).ne'
    positive := inv_pos.mpr hp
    L := L
    le := le
    level := allowed
    q := x.staff.q
    basis := x.staff.basis
    bridge := bridge
    ticket := ticket
    pen := c.nib
    shallow := shallow c.pivot c.i
    w := x.walk T
    budget := budget
    offer := c.offer
    wins := wins c }

theorem scalarRate_of
    (cross : ∃ C, 0 ≤ C ∧ Tile.Cross.{0} C) (absent : Absence) : ScalarRate := by
  intro E K _ _ _ _ _ c R h t α C r φ ha hc hr bound staff profile σ hs
  obtain ⟨P⟩ := tune (Fintype.card R.ι) (d := Module.finrank ℚ E) Module.finrank_pos ha hs
  obtain ⟨z⟩ := staff P.k
  exact Scene.estimate ⟨c,R,h,t,α,σ,P,C,hc,bound,r,hr,φ,profile,z⟩ cross absent

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
