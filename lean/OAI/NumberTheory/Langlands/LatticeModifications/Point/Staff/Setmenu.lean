module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Coins
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Almanac
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost

/-! Fixed season, tray, and correspondences between hot plates and pie financing requests. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t}

open Buffet Rates

structure Spread (r : Treaty R) where
  tray : Patch s
  b : Buffet
  T : R.J → ℝ
  c : Cut s
  v : PieSeason
  weather : S.Metar

abbrev Treaty.plate (r : Treaty R) := Buffet.plates r.pantry
abbrev Treaty.slot (r : Treaty R) := Slots r.pantry

namespace Spread
variable {r : Treaty R} (q : Spread r)

abbrev banks := cinderCount S q.v.s
abbrev checks (z : r.plate) : R.Check where
  cut := q.c
  A := r.A
  i := z.2.idx
  tick := q.T z.2.idx
  dose := q.b.dose q.T z.2

abbrev issues := Garland.Issues l R.chart t.iter R.L R.K q.weather q.v
abbrev bulletin (ρ) := Bulletin t q.weather q.v.s ρ q.tray

structure Valid : Prop where
  treaty : r.Good
  tight : Tight q.T q.b.Z
  γ : q.b.γ = r.γ
  fit : R.Fit q.c q.b.δ
  ε : 0 < q.v.ε
  u0 : 0 < q.v.u0
  cash : q.v.B = q.b.D
  coins : Coins q.b q.v.s q.banks r.A R.K r.tap (1+Real.log ((p.val:ℝ)^t.iter)) (2*t.b+1)
  grant : ∀ᶠ m in comap Micro.M atTop, q.issues m
  report (δ) : Tendsto δ s.U.f (𝓝 1) →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ i in s.U.f, q.bulletin ρ i (δ i)

namespace Valid
variable {q} (v : q.Valid)
include v

lemma ready : R.Ready := v.treaty.ready

lemma good : q.b.Good := v.coins.toGood
lemma close : r.pantry.Close q.c.m q.b.δ := r.close v.fit

variable (z : r.plate)

lemma dose : (q.checks z).dose ∈ Set.Icc (q.b.B / q.b.Z) q.b.W :=
  v.tight.dose v.good z.2

lemma checks : (q.checks z).Good r.P :=
  ⟨v.treaty.tax, v.fit.1.mix, v.fit.2, z.2.shy, (v.tight.all _).1,
    zero_lt_one.trans_le (v.coins.low.trans (v.dose z).1)⟩

lemma enough : (q.checks z).Enough q.v := by
  constructor <;> rw [v.cash]
  · exact v.coins.rich
  · exact ⟨(inv_le_one_of_one_le₀ v.coins.rich).trans (v.coins.low.trans (v.dose z).1),
      (v.dose z).2.trans v.coins.wage⟩
  · exact (mul_le_mul_of_nonneg_left (v.tight.all _).2
      (zero_le_one.trans (v.ready.law.big.trans v.treaty.tax.large))).trans v.coins.tax

lemma error (ρ) (pos : 0 < ρ) :
    ρ / q.v.B + ρ / q.v.B ≤ q.b.δ ^ 2 * q.b.ask ρ := v.cash ▸ v.coins.error ρ pos

end Valid

lemma issue [HaveLocale] (law : S.RoofLaws) (g : r.Good)
    {b : Buffet} {T : R.J → ℝ} (clean : b.Clean) (tight : Tight T b.Z)
    (γ : b.γ = r.γ) {K} (hk : IsCompact K) :
    ∃ β : ℕ, 0 < β ∧ ∀ᶠ x in atTop, ∀ (tray : Patch s), (∀ i, tray.root i ∈ r.race) →
      tray.Roof K (cuspy x) → ∃ q : Spread r, q.Valid ∧ q.tray = tray ∧
        q.b = b.year β x ∧ q.T = T ∧ q.v.s = x := by
  let β := 60*S.g+6
  have pos : 0 < β := Nat.succ_pos _
  obtain ⟨w,cal⟩ := g.ready.toReady.calm law r.race hk
  obtain ⟨A,_,grant⟩ := g.ready.transfer w (power b β) (power_large b pos)
  refine ⟨β,pos,?_⟩
  filter_upwards [cal, grant, (δ_tendsto b pos).eventually g.ready.fits,
    coins clean (60*S.g) r.A R.K r.tap (1+Real.log ((p.val:ℝ)^t.iter)) (2*t.b+1)
      (zero_lt_one.trans_le g.ready.bound) g.tap]
    with x cal lease fit coins tray mem roof
  obtain ⟨c,hc⟩ := fit
  obtain ⟨ε,pε,u,pu,f⟩ := lease
  rw [cuspy, show (0.03:ℝ) = 0.030 by norm_num] at roof
  exact ⟨⟨tray,b.year β x,T,c,⟨x,x^power b β,A*Real.log x,ε,u⟩,w⟩,
    ⟨g,tight,γ,hc,pε,pu,power_eq ..,coins,f,cal tray mem roof⟩,rfl,rfl,rfl,rfl⟩

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
