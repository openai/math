module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.RepriceKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Overtone
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Good.Lane

/-!
# Squeeze booster preview by perturbations of velocity

For real velocity at a Ground: assume bolstered previews at nearby faster
rational velocities; these can use the clearance layout selected there.
Importantly, they have the **same** Cab (at the new Site) and spindle.
So:
* We can obtain Offers using a single rational neighbor; the common
  stock criterion unlocks Courts at all these neighbors.
* Widths needed for lease fall in a common earned region for the Quest receipts.
* The kernel comparisons are actual inclusions at these widths; combine
  with convergence of geometric charges.
* Thus we can use the preview limit mechanism (Overtone).

-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Mandate Cuisine Supply PIT Sleeve
open Filter _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P}

section Economics

/-! Dependence of charges, crossing and allowances on velocity. -/

lemma charge_cont {ι : Type} [Fintype ι] {d : ℕ} {V : Type}
    [AddCommGroup V] [Module ℝ V] {w : ι → ℝ} (pos : ∀ i, 0 < w i)
    (n : ι → ℕ) (e : ι → V) (F : StencilForm d V) (x : V) (j : ℝ) :
    ContinuousAt (fun v => Ribbon.charge n v e F x j) w := by
  unfold Ribbon.charge Vol.expansion
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro _ _
  apply tendsto_finsetSum
  intro _ _
  refine Tendsto.smul (tendsto_const_nhds.mul ?_) tendsto_const_nhds
  apply tendsto_finsetProd
  intro i _
  exact (((continuous_apply i).continuousAt.tendsto).inv₀ (pos i).ne').pow _

lemma debit_cont {q : l.Quake} {b : q.Balanced false} (B : Wall.Brocade (q.oneShape false b))
    {w : S.clock.Panel → ℝ} (pos : ∀ i, 0 < w i) (r j x z) :
    ContinuousAt (fun v => Ribbon.debit B r v j x z) w := by
  have row : Continuous (Ribbon.row q b) := continuous_pi fun _ => continuous_apply _
  have rp : ∀ i, 0 < Ribbon.row q b w i := fun _ => pos _
  exact continuousAt_const.mul ((charge_cont rp ..).comp row.continuousAt)

variable (q : Policy H)

abbrev quote (f : S.FanMap) (x : Qty) (u : ℚ) (z : Worth.Mask S) (v : S.clock.Panel → ℝ) :=
  xi H.rise q.lounge.weave f v q.j P.F P.t.colors x u z

lemma quote_cont (h : P.Good) (f x u z) : ContinuousAt (quote q f x u z) P.s.w :=
  continuousAt_const.mul <|
    (ClockData.contact_speed_cont h.sane.native.pos ..).sub
      (debit_cont _ h.sane.native.pos ..)

lemma fee_cont (h : P.Good) (j x z) :
    ContinuousAt (fun v => Quest.fee (P.drive v) j x z) P.s.w :=
  continuousAt_const.mul (ClockData.contact_speed_cont h.sane.native.pos
    (S.clock.signed (S.clock.span (P.polar P.F (fun i => (x i : ℝ))))) j)

/-- Driven economics; only the layout-independent slate/plan is used. -/
abbrev nearby (v) := q.drive v (q.L.drive v)

variable {q}

lemma pass {a u u' z} (c : q.passage a u u' z) {v} (fast : P.s.w ≤ v) :
    (nearby q v).passage a u u' z :=
  let ⟨⟨θ, t, b, l, gap⟩, slide⟩ := c
  ⟨⟨θ, t, b, fun i => (l i).trans (fast i), gap⟩, slide⟩

lemma also (h : P.Good) {a x u u' z δ} (c : q.allow a x u u' z δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ v in 𝓝 P.s.w, P.s.w ≤ v → ∃ δ' ≤ δ + ε, (nearby q v).allow a x u u' z δ' := by
  obtain ⟨pos, pos', f, sub, ⟨θ, t, b, l, gap⟩, slide, rfl⟩ := c
  filter_upwards [(quote_cont q h f x u' z).tendsto.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ ep))] with v lo
  intro fast
  exact ⟨_, lo.le, pos, pos', f, sub, ⟨θ, t, b, fun i => (l i).trans (fast i), gap⟩, slide, rfl⟩

end Economics

abbrev Covers (P : Site l y) (j : ℚ) (τ : ℝ) :=
  ∀ {x}, (strait P τ).Wide x → Quest.Snow P j x

lemma covers {j : ℚ} (pos : 0 < j) {g τ : ℝ} (room : g * j ≤ τ)
    (h : P.Good) (clear : P.Clear g) : Covers P j τ := by
  intro x w
  have left : (strait P τ).left.hub = (P.i : Col) := Prod.ext (h.slot_x P.i.property).symm rfl
  have right : (strait P τ).right.hub = (P.j : Col) := Prod.ext (h.slot_y P.j.property).symm rfl
  exact Quest.snow_of_clear h clear pos w.1
    (left ▸ room.trans w.2.1.le)
    (right ▸ room.trans w.2.2.le)

section

variable [Serre.Available.{0}] {I : Type} {M : Machine I}
  (q : Policy H) (r : Cab M P) (c : Quest.CurtainFor r)
  (k : Primetime.Booth r.bare) (J : UFrame ℕ) (e : ℕ → Book H)

abbrev basePlan := (q.slate r k).plan (Quest.recipe r c q.j)

abbrev overtaking (v : S.clock.Panel → ℝ) : Plan (r.station P.F) r.bare (Worth.Mask S) :=
  basePlan (nearby q v) (r.drive v) c k

abbrev Running (v) :=
  ∃ L, ((q.drive v L).boost (fun i => (e i).drive v)).Bolster J
    ((q.drive v L).slate (r.drive v) k) (Quest.recipe (r.drive v) c q.j)

variable {q r c k J e}

/-- Choose baton stock at one fast neighbor.
Offers ignore the velocity; so does the stock criterion.
Thus we get Courts at all neighbors furnishing bolstered previews. -/
lemma offers {v} (first : Running q r c k J e v)
    {b x u} (turn : ((basePlan q r c k).side b).turn x u) :
    ∃ t, ((basePlan q r c k).side b).Offers J x u t ∧
      ∀ w, Running q r c k J e w → (overtaking q r c k w).Courts J b x u t := by
  obtain ⟨_, a⟩ := first
  obtain ⟨t, stock, test⟩ := a.stock (a := b) turn
  refine ⟨t, stock, ?_⟩
  rintro w ⟨_, d⟩
  exact d.courts (a := b) turn t test

variable [Quest.License]

/-- Overtone data at a sequence of fast neighbors. -/
lemma compare (cab : Quest.GoodCab r c) (paid : Covers P q.j q.τ)
    {v : ℕ → S.clock.Panel → ℝ}
    (lim : Tendsto v atTop (𝓝 P.s.w)) (fast : ∀ i, P.s.w ≤ v i)
    (legal : ∀ᶠ i in atTop,
      Quest.GoodCab (r.drive (v i)) c ∧ Covers (P.drive (v i)) q.j q.τ)
    (run : ∀ᶠ i in atTop, Running q r c k J e (v i)) :
    Overtone (basePlan q r c k) J atTop (fun i => overtaking q r c k (v i))
      (strait P q.τ).Wide (Quest.fee P q.j) (fun i => Quest.fee (P.drive (v i)) q.j) where
  wage h := h.wide
  rise h := h.white.nonneg
  good _ := (Quest.License.shines cab q.j).good_on (fun _ _ => paid)
  casts := by
    filter_upwards [legal, run] with i s a
    obtain ⟨_, b⟩ := a
    exact ⟨rfl, rfl, rfl,
      fun _ => (Quest.License.shines s.1 q.j).good_on (fun _ _ => s.2), b.toPreview⟩
  climb := by
    filter_upwards [legal] with i s
    intro _ _ _ _ _ _ w z
    exact Quest.License.mono cab s.1 (fast i) (paid w) (s.2 w) z
  wageCont x z _ := (fee_cont cab.1 q.j x z).tendsto.comp lim
  joy a x u z := (quote_cont q cab.1 (q.mark a) x u z).tendsto.comp lim
  color h := Eventually.of_forall fun i => pass (q := q) h (fast i)
  plus h _ ep := (lim.eventually (also (q := q) cab.1 h ep)).mono fun i s => s (fast i)
  sings t := by
    obtain ⟨_, a⟩ := run.exists
    obtain ⟨s, stock, use⟩ := offers a t
    exact ⟨s, stock, run.mono (fun _ => use _)⟩

end

public theorem reprice [TuneLaw] (license : ∀ [Serre.Available.{0}], Quest.License) :
    RepriceKit where
  squeeze := by
    intro _ K _ _ S p l y P H q I M r c J k pos g clear room cab e bolster
    change Quest.GoodCab r c at cab
    obtain ⟨v, lim, gt, rat⟩ := rat_descenders P.s.w
    have fast i : P.s.w ≤ v i := fun j => (gt i j).le
    have : Quest.License := license
    have : (r.station P.F).U.CI := (Quest.License.shines cab q.j).fair.ci
    refine TuneLaw.transfer <| compare (q := q) (e := e)
      cab (covers pos room cab.1 clear) lim fast ?_ ?_
    · filter_upwards [lim.eventually cab.drive, lim.eventually cab.1.drive_rat,
        lim.eventually clear.drive] with i a b c
      have h := b (rat i)
      exact ⟨a h, covers pos room h c⟩
    · exact (lim.eventually bolster).mono fun i b => b (rat i) (fast i)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
