module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Coin

/-! # Bid tail price in office -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Campaign Filter _root_.Topology AG Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  {a : Airspace s} {P : Dome (l.imprint hΩ) a.fan} {n : ℕ}

attribute [local instance] imprintAction duoAction doubledAction

variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  {r : Station I l y} {A : Badges} {v : Viewport U}
  {H : Surface (U.Sky (r.poses A)) E} {Z : Finset ℕ} {M : Layout l y Z}
  {k : Mask S}

abbrev meter (hΩ : Ω.Nonempty) (k : Mask S) (r : PlaqueRoot (l.imprint hΩ).plaques) :=
  l.fare k r.S / (l.geometry.pi Unit).vol.real ↑r.K

namespace Office
variable (o : a.Office r A v H M)

abbrev bid (P : Dome (l.imprint hΩ) a.fan) (n k j d) :=
  (o.axis.roll Ω k).bid H (a.post P n j d)

lemma bankable (q : a.Desk P) :
    (o.wharf Ω k).Bankable (q.port n k) Poster.area a.shape.duo.dim
      (r.s0.sigma A / a.shape.duo.dim.factorial) := by
  have hf : r.s0.sigma A / a.shape.duo.dim.factorial = factor r A Z := by
    exact congrArg (fun d : ℕ => r.s0.sigma A / d.factorial)
      (card_pegboard o.views o.axis.seen).symm
  rw [hf]
  exact o.hot.toTreasurer.bankable o.active o.axis.seen

end Office

namespace Desk
variable {q : a.Desk P} {j : ℝ} {d : P.Fees} {cost : ℝ}

def Trades (q : a.Desk P) (n : ℕ) (k : Mask S) (cost : ℝ) : Prop :=
  (q.booth n).OpenForSale (VG l.field.K) (meter hΩ k) a.shape.duo.dim cost

variable [HaveLandings]

lemma Trades.sells (t : q.Trades n k cost) (hk : ↑k ⊆ Ω) :
    (q.port n k).Sells Poster.area a.shape.duo.dim cost :=
  (HaveLandings.ticketed_tame l hΩ k hk).sells (one_smul _)
    (Booth.OpenForSale.sellable t)

variable [Roofs] [SteadyRoofs] [BrowseRoofs] [RadialRoofs]
  (o : a.Office r A v H M)
  (t : q.Trades n k cost) (hk : ↑k ⊆ Ω)

include t hk

lemma Ask.tail {g} (ask : q.Ask n 1 o.weights j d g) {b}
    (hb : (o.axis.roll Ω k).Strikes H b g.atD) :
    TailLE (o.bid P n k j d) b (r.s0.sigma A / a.shape.duo.dim.factorial * cost) := by
  have h := (ask.toll o one_pos).tail (o.bankable q) (t.sells hk)
    ask.bright.capped zero_le_one hb o.rich_wharf
  rwa [one_pow,mul_one] at h

lemma Ask.tail_bot (ask : q.Ask n 1 o.weights j d 0) :
    TailLE (o.bid P n k j d) ⊥ (r.s0.sigma A / a.shape.duo.dim.factorial * cost) :=
  ask.tail o t hk (Registry.strikes_free le_rfl)

lemma Covers.tail_trim (c : q.Covers 1 o.weights j d) (b : a.Radiant P n j d)
    {e} (low : a.Bright P n j e) {δ} (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (sel : q.Φ = d - e) (le : q.δ ≤ δ) :
    TailLE (lower δ (o.bid P n k j d)) (o.bid P n k j e)
      (r.s0.sigma A / a.shape.duo.dim.factorial * cost) :=
  ((c.ask_trim b low (by rwa [abs_of_nonneg lo]) sel le).tail o t hk
    (Registry.strikes_bid o.rich_wharf low.capped)).le (b.lower o.rich_wharf lo hi) le_rfl

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
