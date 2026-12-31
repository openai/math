module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage
import OAI.NumberTheory.Langlands.LatticeModifications.Willet.RankVoucher
import OAI.NumberTheory.Langlands.LatticeModifications.Account
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Teller

/-!
# Rank joint badge by reflection from an actual appointment

We have a family of opals at a horizontal rank appointment. Suppose
their images at one actual appointment, a realization, satisfy the
`Pin` criterion jointly. We recover, at rank:

* The badge (vanishing plate) at any finite join is the meet of
  badges.
* The constraints are independent: each badge spans the top with
  the meet of any finitely many of the others.

These conclusions at a nonnegative yaw are in the order tested by
OrdMark at high widths (`Below` of `Oriel`). The actual
appointment has them already by `Pin`. We first prove the claim on
joins at rank from visibility at the realization (controlling
debt). We then get spanning since the defect at rank is at most
that at realization (comparing unnormalized defects yearwise via
a common lower bound, exact at rank; then using unit calibration).

Single-year estimates: see `Willet.RankVoucher`. Induction similar
to `Pin.joint_badge`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open ArithmeticIntersections Arith Supply Solo KH _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union PIT Filter
open Oriel (Twin Below)
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}] [Reamp.{0}]
  {W : Palace S} (P : Pulp W)
  {I ι : Type} {U : UFrame I} (m : (P.seat.script.theme I).Records)

abbrev crest (o : P.seat.Opals) (y : ℚ) := XP.brow (P.seat.lights o I) m y

/-- Joint badge and independence at horizontal rank. -/
structure Spread (U : UFrame I) (f : Face) (o : ι → P.seat.Opals) : Prop where
  joint {y} : 0 ≤ y → ∀ s : Finset ι, Twin (m.station U f)
    (crest P m (s.sup o) y) (meet s fun i => crest P m (o i) y)
  bu {y} : 0 ≤ y → ∀ {s : Finset ι} {i}, i ∉ s →
    Below (m.station U f) ⊤ (crest P m (o i) y ⊔ meet s fun j => crest P m (o j) y)

variable (d : Deck U) (f : Face) (wa : P.act.Warranty W.shop P.l (W.fleet P.p))

/-- The realization, as an actual foyer for use with Pin. -/
abbrev foyer (H : ℝ) : Foyer P I :=
  ⟨wa, U, d, f, P.realize m, H⟩

variable {P m d f wa}

section
variable {j : ℕ} {H : ℝ} (v : P.Viable) (h : P.RankDeck f d m) (s : f.slots = {j})
local notation "R" => m.station U f
local notation "X" => foyer P m d f wa H

include v h s

-- Compute OrdLE by controlling rank gap in actual units.
private lemma transfer {B C : Plate ((P.seat.years I).lamp m)} {x : Qty}
    (le : ∀ A n, OrdMark R x A n →
      ∃ g : I → ℝ, Tendsto (fun i => g i / ((P.realize m).station U f).unit n i) U.f (𝓝 0) ∧
        ∀ᶠ i in U.f, gap (B i (A i)) (C i (A i)) ≤ g i) :
    OrdLE R x B C := by
  intro A n a
  obtain ⟨g, t, b⟩ := le A n a
  have k := t.div_const P.vol
  rw [zero_div] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards with i
    exact div_nonneg ((gap_nonneg ..).trans_eq ((P.seat.tailor.actor W.shop).gap_cost () ..).symm)
      (((R).s i).unit_pos (n i)).le
  · filter_upwards [b, h.unit_realize v.toFits s a] with i le e
    rw [div_div, mul_comm, ← e]
    exact div_le_div_of_nonneg_right (((P.seat.tailor.actor W.shop).gap_cost () ..).le.trans le)
      (((R).s i).unit_pos (n i)).le

private lemma twin {B C : Plate ((P.seat.years I).lamp m)}
    (le : ∀ᶠ x in Oriel.upper f, ∀ A n, OrdMark R x A n →
      ∃ g : I → ℝ, Tendsto (fun i => g i / ((P.realize m).station U f).unit n i) U.f (𝓝 0) ∧
        ∀ᶠ i in U.f, rdist (B i (A i)) (C i (A i)) ≤ g i) :
    Twin R B C := by
  constructor
  · filter_upwards [le] with x l
    refine transfer v h s fun A n a => ?_
    obtain ⟨g, t, e⟩ := l A n a
    exact ⟨g, t, e.mono fun _ b => (gap_le_rdist ..).trans b⟩
  · filter_upwards [le] with x l
    refine transfer v h s fun A n a => ?_
    obtain ⟨g, t, e⟩ := l A n a
    exact ⟨g, t, e.mono fun _ b => (gap_le_rdist ..).trans ((rdist_comm ..).le.trans b)⟩

variable [W.Equipped] [W.Installed] [Lander.PrintedKit] {y : ℚ}

private lemma empty : Twin R (crest P m ⊥ y) ⊤ := by
  refine twin v h s (Eventually.of_forall fun _ _ _ a => ⟨fun _ => 0, ?_, ?_⟩)
  · simp only [zero_div]
    exact tendsto_const_nhds
  · filter_upwards [h.ok.sound h.under.valid, a.allowed.valid, a.plain] with i sound valid plain
    change rdist (seatCut P ⊥ y ..) ⊤ ≤ 0
    rw [seatCut_bot P P.capital sound valid plain, rdist_self]

private lemma join {b c : P.seat.Opals}
    (vb : (X).Visible (P.gift b) y) (vc : (X).Visible (P.gift c) y) :
    Twin R (crest P m b y ⊓ crest P m c y) (crest P m (b ⊔ c) y) := by
  apply twin v h s
  filter_upwards [vb, vc] with x xb xc A n a
  let D (o : P.seat.Opals) (i) :=
    let w := word (m i) (A i)
    gap (o y w) ((m i).plan w) * (W.bg.fuel S).ribbon w
  refine ⟨fun i => D b i + D c i, ?_, ?_⟩
  · let T := (P.realize m).station U f
    have e (o : P.seat.Opals) (xs : Shown wa U f (P.realize m) x (fun _ => P.gift o) y) :
        Tendsto (fun i => D o i / T.unit n i) U.f (𝓝 0) := by
      refine (xs.2 (Pulp.ord_realize a)).congr fun i => ?_
      dsimp only [D]
      erw [← P.turn.gap_app (o y _)]
      rfl
    simp only [add_div]
    simpa only [add_zero] using (e b xb).add (e c xc)
  · filter_upwards [h.ok.sound h.under.valid, a.allowed.valid, a.plain] with i sound valid plain
    exact rank_joint P P.capital sound valid plain b c y

-- Reflect spanning from realization.
private lemma pair {b c : P.seat.Opals}
    (span : Below (X).station ⊤ ((X).badge (P.gift b) y ⊔ (X).badge (P.gift c) y)) :
    Below R ⊤ (crest P m b y ⊔ crest P m c y) := by
  filter_upwards [span] with x sp
  apply transfer v h s
  intro A n a
  let V := wa.plate.win.view H
  let C (o : P.seat.Opals) (i : I) :=
    high wa.tailor V W.shop (P.gift o) (P.realize m i) y (A i)
  refine ⟨fun i => gap ⊤ (C b i ⊔ C c i), ?_, ?_⟩
  · apply (sp A n (Pulp.ord_realize a)).congr
    intro i
    exact congrArg (· / _) ((wa.tailor.actor W.shop).gap_cost V ..)
  · filter_upwards [h.ok.sound h.under.valid, (h.realize_ok v).sound h.under.valid,
        a.allowed.valid, a.plain] with i sound sound' valid plain
    refine le_trans ?_ (floor_sum V wa.capital sound' valid plain (P.gift b) (P.gift c) y)
    refine (rank_sum P P.capital sound valid plain b c y).le.trans ?_
    have e (o : P.seat.Opals) (w) : P.turn (o.gem y w) = (P.gift o).gem y w := by
      unfold Backdrop.Opals.gem
      split
      · exact P.turn.app_bot
      · rfl
    dsimp only
    erw [← P.turn.rk_app, P.turn.app_inf, P.turn.app_inf, e, e]
    exact le_rfl

end

theorem spread [W.Equipped] [W.Installed] [Lander.PrintedKit] {j : ℕ} {H : ℝ}
    (v : P.Viable) (h : P.RankDeck f d m) (s : f.slots = {j})
    (o : ι → P.seat.Opals)
    (p : (foyer P m d f wa H).Pin fun i => (o i).visit P.turn) :
    Spread P m U f o := by
  have joint {y} (hy : 0 ≤ y) (t : Finset ι) :
      Twin (m.station U f) (crest P m (t.sup o) y) (meet t fun i => crest P m (o i) y) := by
    classical
    induction t using Finset.induction_on with
    | empty => exact empty v h s
    | @insert i t _ ih =>
      rw [Finset.sup_insert, meet_insert]
      have vt := p.joint_visible hy t
      rw [← Inspector.visit_sup] at vt
      exact (join v h s (p.visible i hy) vt).symm.trans (Blo.inf_twin (.refl _) ih)
  refine ⟨joint, ?_⟩
  intro y hy t i hi
  have base := (p.bu hy hi).trans (Blo.sup_mono Blo.refl (p.joint_badge hy t).2)
  rw [← Inspector.visit_sup] at base
  exact (pair v h s base).trans (Blo.sup_mono Blo.refl (joint hy t).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Willet
