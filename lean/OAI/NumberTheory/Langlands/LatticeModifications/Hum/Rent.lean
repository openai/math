module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Rink
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Move
public import OAI.NumberTheory.Langlands.SemiRotor
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

/-!
# Renting from a rink

Puts together corner tickets, prices of the simplex stripes, and
the two/two-plus-one directions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


open Supply Vacuum Dust Kiln Strings
namespace Rink

variable {I ι : Type} [Fintype ι] {U : UFrame I} {g : I → Gear} {b : Player g}
  {P : Curve} {u h : I → ℝ} {δ : ℝ} {r : Rink U ι P u h δ}
  {A C : Badges} {c : Cell Badge} {a ℓ : ℝ}

variable {τ : Tuning} {J : Finset Badges}

private def zoom (r : Rink U ι P u h δ) (τ : Tuning) : Tuning :=
  ⟨τ.arity, fun j => r.k * τ.width j⟩

private lemma debt (r : Rink U ι P u h δ) (τ : Tuning) (J) :
    (r.zoom τ).debt J = r.k * τ.debt J := by
  simp [Tuning.debt, Tuning.cost, zoom, Finset.mul_sum, mul_div_assoc]

private lemma warm (r : Rink U ι P u h δ) (wm : τ.Warm J) : (r.zoom τ).Warm J :=
  fun j hj => mul_pos r.pos (wm j hj)

private abbrev meter (r : Rink U ι P u h δ) (i) := r.t i * u i

private lemma positive (r : Rink U ι P u h δ) : ∀ᶠ i in U.f, 0 < r.meter i :=
  r.thin.mono fun _ h => mul_pos h.2.1 h.2.2.2

private lemma Patron.eventual (x : r.Patron b A a) : r.meter =ᶠ[U.f] x.d.m :=
  x.meter.mono fun _ hi => hi.symm

private lemma beat {Y : Wire g} (x : r.Patron b A a) (z : r.Patron b C ℓ)
    {f} {y : Dancer ι U Y} (h : Dancer.Tango r.q f x.d y z.d) :
    Dancer.Beat r.q f x.d y z.d r.meter :=
  ⟨h, x.density.trans z.density.symm, x.eventual, z.eventual, r.positive⟩


private def price (r : Rink U ι P u h δ) (S : Set (ι → ℝ)) (w : ℝ) :=
  r.ρ * volume.real (S ∩ Tile ι (r.k * w))

private lemma Patron.size (x : r.Patron b A a) (S) :
    x.d.panel.size S = r.price S a := by
  unfold Crystal.Screen.size Crystal.Screen.region Dancer.panel price
  rw [x.density, x.width]

private lemma Patron.stripe (x : r.Patron b A a) {S} (hs : MeasurableSet S)
    (wm : τ.Warm J) :
    x.d.panel.size (stripe S x.d.panel.B ((r.zoom τ).debt J)) =
      r.price S a - r.price S (a - τ.debt J) := by
  rw [x.size, Dancer.panel, x.width, price, stripe_volume hs (r.warm wm).debt_nn,
    debt, mul_sub, price, price, mul_sub]

variable [Nonempty ι]

private lemma univ_price (r : Rink U ι P u h δ) (ha : 0 < a) :
    r.price univ a = P a := by
  rw [price, univ_inter, Tile.size (mul_pos r.pos ha).le, r.cost a ha]

private lemma lane_price (r : Rink U ι P u h δ) (j : ι) (hl : 0 < ℓ) (ha : ℓ < a) :
    r.price (lane j (r.k * ℓ)) a = P a - P (a-ℓ) := by
  rw [price, lane_volume _ (mul_pos r.pos hl),
    ← r.univ_price (hl.trans ha), ← r.univ_price (sub_pos.mpr ha)]
  simp [price, mul_sub]


variable [SemiRotorKit.{0,0}] [Serre.Available.{0}]

private lemma ice {H : Cut (wire b c.A)} (on : ∀ᶠ i in U.f, (g i).On)
    (hd : 0 < δ) (wm : τ.Warm c.G) (room : τ.debt c.G < a)
    (cold : r.Cold b c a τ H) :
    ∀ᶠ i in U.f, Rime (g i).g (b i) P c a τ (u i) (h i) δ (H i) := by
  obtain ⟨x, mark, jobs⟩ := cold
  obtain ⟨l, rl⟩ := x.d.rail MeasurableSet.univ (r.zoom τ)
  have ha := wm.debt_nn.trans_lt room
  have span := rl.toBand.span x.eventual r.positive hd
  have under := (rl.last c.G).under x.eventual r.positive hd mark (by
    rw [Dancer.panel, x.width, debt, mul_sub]
    exact fun _ hu h => h.2 hu)
  rw [x.size, r.univ_price ha] at span
  rw [x.stripe MeasurableSet.univ wm, r.univ_price ha, r.univ_price (sub_pos.mpr room)] at under

  have move (j) (hj : j ∈ c.G) : ∀ᶠ i in U.f, ∃ z,
      Kiln.Screen.Roll (Strings.Shutter.toScreen z) (r.s i) (r.t i) ∧
        Tickets (g i).g (l i) z c.G j (τ.arity j)
          (sing b c.A j (c.A ∪ j) i) (δ * r.meter i) := by
    obtain ⟨y, z, rolls, tango⟩ := jobs j hj
    obtain ⟨d, gate, roll⟩ := rolls.gate MeasurableSet.univ ((r.zoom τ).radius x.d.panel.B j)
    exact ((beat x z tango).tickets (i := Classical.ofNonempty)
      on rl gate (r.warm wm) hj y.width (fun _ _ _ _ _ => mem_univ _) hd).mono
        fun _ h => ⟨_, roll _, h⟩
  filter_upwards [r.thin, span, under, (eventually_all_finset _).mpr move] with i t s p m
  exact ⟨_, _, t.1, t.2.1, t.2.2.1, l i,
    fun _ _ e => rl.fair i _ _ (by rw [debt, debt, e]), s, p, m⟩


private lemma coal {y : Badges} {r : Rink U ι P u (fun i => (g i).g.W) δ}
    (on : ∀ᶠ i in U.f, (g i).On) (hd : 0 < δ) (wm : τ.Warm c.G) (room : τ.debt c.G < a)
    (hy : y ∈ c.G) (hot : r.Hot b c y a τ) :
    ∀ᶠ i in U.f, Lava (g i).g (b i) P c y a τ (u i) δ := by
  let K := c.G.erase y
  let B := c.A ∪ y
  obtain ⟨x, w, jobs⟩ := hot
  have sub : K ⊆ c.G := Finset.erase_subset ..
  have hk := (wm.debt_le sub).trans_lt room
  have ha := wm.debt_nn.trans_lt room
  have hl := wm _ hy
  have ar : τ.width y < a+τ.width y := lt_add_of_pos_left _ ha
  have kr : τ.width y < a+τ.width y - τ.debt K := by linarith only [hk]

  let j : ι := Classical.ofNonempty
  have gg := mul_pos r.pos hl
  have hs : MeasurableSet (lane j (r.k * τ.width y)) := lane_meas
  obtain ⟨l, rl⟩ := x.d.rail hs (r.zoom τ)
  have span := rl.toBand.span x.eventual r.positive hd
  have last := (rl.last K).span x.eventual r.positive hd
  rw [x.size, r.lane_price j hl ar, add_sub_cancel_right] at span
  rw [x.stripe hs (wm.mono sub), r.lane_price j hl ar, r.lane_price j hl kr, add_sub_cancel_right,
    show a + τ.width y - τ.debt K - τ.width y = a - τ.debt K by ring,
    sub_sub_eq_add_sub, add_sub_right_comm (_ - _)] at last
  obtain ⟨_, safe⟩ := safe_lane j (B := x.d.panel.B) (g := r.k * τ.width y)
    (D := (r.zoom τ).debt K) (by
    rw [Dancer.panel, x.width, debt, ← mul_sub]
    exact mul_le_mul_of_nonneg_left kr.le r.pos.le)

  obtain ⟨R⟩ := Dancer.exists_recital (y := w.d) on r.q (v := tip j (r.k * τ.width y)) (by
    rw [Crystal.Screen.region, Dancer.panel, w.width]
    exact tip_closure _ gg)
  have rise {p : I → Prop} (hp : ∀ᶠ i in U.f, p i) : ∀ᶠ t in R.world.f, p t.2 :=
    (R.V.eventually_prod).mpr (.of_forall fun _ => hp)
  have stage (k) (h : k ∈ K) : ∀ᶠ t in R.world.f,
      ∃ z n,
        Kiln.Screen.Roll (Strings.Shutter.toScreen z) (r.s t.2) (r.t t.2) ∧
        Tickets (g t.2).g (l t.2) z K k (τ.arity k) (sing b B k (B ∪ k) t.2) (δ * r.meter t.2) ∧
        r.meter t.2 * (P (a + τ.width k) - δ) ≤ Kiln.Band.span n ∧
        Side n z.toScreen (Palet.plug (R.play t).val (sing b (c.A ∪ k) y (B ∪ k) t.2))
          (δ * r.meter t.2) := by
    obtain ⟨v, n, z, rolls, tango, extra⟩ := jobs k h
    obtain ⟨d, gate, roll⟩ := rolls.gate hs ((r.zoom τ).radius x.d.panel.B k)
    have move := (beat x z tango).tickets on rl gate (r.warm (wm.mono sub)) h v.width safe hd
    obtain ⟨p, hp⟩ := n.d.band MeasurableSet.univ
    have vol := hp.span n.eventual r.positive hd
    rw [n.size, r.univ_price (add_pos ha (wm _ (sub h)))] at vol
    filter_upwards [rise move, rise vol, R.side (beat n z extra) hp gate hd] with t a b c
    exact ⟨_, _, roll _, a, b, c⟩

  suffices h : ∀ᶠ t in R.world.f, Lava (g t.2).g (b t.2) P c y a τ (u t.2) δ from
    ((R.V.eventually_prod).mp h).exists.choose_spec
  filter_upwards [rise r.thin, rise span, rise last, R.ready,
    (eventually_all_finset _).mpr stage] with t ht s p e w
  exact ⟨_, _, ht.1, ht.2.1, ht.2.2.1, l _, R.play t,
    fun _ _ i => rl.fair _ _ _ (by rw [debt, debt, i]), s, p, e, w⟩

end Rink

public theorem rinkAPI [SemiRotorKit.{0,0}] [Serre.Available.{0}] : RinkAPI where
  ice := Rink.ice
  coal := Rink.coal

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
