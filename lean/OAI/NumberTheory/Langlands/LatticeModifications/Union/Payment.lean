module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Account
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Read

/-!
# Payment in every scalar subwindow

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Pad Bursary Inspector Observance LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

private lemma epi {C : Ac.{0}} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (h : f.Epic) (a b : Sb Y) : rdist a b ≤ rdist (f.pull a) (f.pull b) := by
  have le := f.dist_push_le (f.pull a) (f.pull b)
  rw [h.push_pull, h.push_pull] at le
  exact le

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer

section
variable (s : Foyer P I) (A : I → Tokens) (n : I → Marker)

abbrev Funded (d : ℝ) (k : s.Job) (q : s.opening d) : Prop :=
  s.QuotesAt A n (fun _ => d) k q

-- Encode in a year-dependent ribbon. Trick to access existing accounting
-- identities. Only at yaw one and inhabited word.
private abbrev encode (k : s.Job) : I → Ribbon P.out S := fun i _ => k i

private abbrev issue (d : ℝ) (k : s.Job) : s.opening d :=
  plateAt s.wa s.m d (encode s k) 1

end

variable {s : Foyer P I} {A : I → Tokens} {n : I → Marker}
  {x : Qty} {j : ℕ} {k : s.Job} {Q : Plate s.lamps}

variable (b : s.Booked j x A n)

-- Like Account, here for a shifted-width appointment.
abbrev Booked.stay := Held.stay b.medal.setup

include b
omit [Serre.Available] in
lemma charges : ∀ᶠ i in s.U.f, b.stay.Charges A n i := by
  filter_upwards [b.stay.sound, b.medal.allowed.valid, b.stay.kit,
    b.medal.plain, b.medal.word, b.medal.unit, b.medal.receipts, b.medal.slots]
    with i sound valid kit plain eq unit recp slots
  change b.stay.actualWord A i = _ at eq
  change A i ⊆ (b.stay.d.kit i).tokens at valid
  rw [← kit] at valid
  refine ⟨sound, valid, plain, eq, ?_, ?_⟩
  · have paid : (A i).pay.Nonempty :=
      Finset.image_nonempty.mp (show (A i).pay.slots.Nonempty from
        slots.symm ▸ b.stay.nonempty.image _)
    rw [eq, recp.cash]
    exact paid.image _
  · rw [eq]
    exact unit

variable [Lander.PrintedKit]

/-- Like Manacle's `shown_pre`, allowing variable aperture schedule. -/
lemma Booked.quote_strict [SprintKit] {D : Daylight S} {C : Census}
    (permit : KH.Permit D C s.wa)
    {o : Ribbon P.out S} {z : ℚ} {B}
    (u : Shown s.wa s.U s.G s.m x (fun _ => o) z)
    (test : OrdMark s.station x B n) (e) :
    s.QuotesAt B n e (fun _ => o z) (s.signboard e o z) := by
  apply squeeze_zero' (.of_forall fun i =>
    div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le) _ (u.2 test)
  filter_upwards [permit.charges (b.stay.tier test)] with i g
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  have h := s.wa.capital.high_debt (Cloud.normalize (e i)) o g.sound g.valid g.plain z
  erw [g.gem (fun h => u.1 h i)] at h
  exact h

omit [Serre.Available] in
private lemma funded_issue (fit : (s.theatre j).FitsScore A k) (d) :
    s.Funded A n d k (issue s d k) := by
  change Tendsto (fun i =>
    gap (k i (b.stay.letters A i)) (b.stay.plan i (b.stay.letters A i)) /
      b.stay.billUnit i (b.stay.letters A i)) s.U.f (𝓝 0) at fit
  apply squeeze_zero' (.of_forall fun i =>
    div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le) _ fit
  filter_upwards [charges b] with i good
  rw [← good.agree, ← good.normalize]
  apply div_le_div_of_nonneg_right _ (s.marker_pos n i).le
  have hi := s.wa.capital.high_debt (Cloud.normalize d) (encode s k i)
    good.sound good.valid good.plain 1
  erw [good.gem (fun e => (one_ne_zero e).elim)] at hi
  exact hi

omit [Serre.Available] in
lemma Booked.exists_funded (fit : (s.theatre j).FitsScore A k) (d) :
    ∃ q : s.opening d, s.Funded A n d k q :=
  ⟨_, funded_issue b fit d⟩

variable [Fintype ι] {C : Census} {g : Rise P.l Unit} {a : ι → District g}
  {y : ℚ} {u : Program C a} {d : ℝ}

omit [Lander.PrintedKit] in
lemma Funded.decoded {v} {q : s.opening d} (h : s.Funded A n d k q)
    (relay : Relay P.out P.l)
    (kg : s.glow j y A u (s.mist d k))
    (vg : s.glow j y A u v) :
    s.Decoded A n v q := by
  have gap : Tendsto (fun i =>
      rdist (v i (b.stay.letters A i)) (s.mist d k i (b.stay.letters A i)) /
        b.stay.billUnit i (b.stay.letters A i) / (Cloud.normalize d : ℝ)) s.U.f (𝓝 0) := by
    simpa only [zero_div] using ((relay.pin vg kg).div_const (Cloud.normalize d : ℝ))
  intro ε hε
  filter_upwards [h.eventually (ge_mem_nhds hε), gap.eventually (ge_mem_nhds hε), charges b]
    with i eq close good
  apply Deciphers.certify s.wa (k i (s.letters A i)) eq
  rw [← good.agree, ← good.normalize] at close
  rw [div_right_comm]
  exact close

omit [Serre.Available] in
lemma decoding_unique {v} {p q : s.opening d}
    (hp : s.Decoded A n v p) (hq : s.Decoded A n v q) :
    Tendsto (fun i =>
      rdist (p i (A i)) (q i (A i)) / s.station.unit n i) s.U.f (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ he => .of_forall fun i =>
      he.trans_le (div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le)
  intro ε hε
  obtain ⟨e, he, lt⟩ := exists_between hε
  have he' : 0 < e / 4 := by positivity
  filter_upwards [hp _ he', hq _ he', charges b] with i hi hj good
  apply lt_of_le_of_lt _ lt
  apply le_trans _ (hi.pin hj (s.marker_pos n i))
  apply div_le_div_of_nonneg_right _ (s.marker_pos n i).le
  let f := (P.act.armor.eye (Cloud.normalize d)).eval.map
    (s.wa.plate.actor.bill (s.m i) (A i))
  have ep := (s.wa.capital.validate (Cloud.normalize d) good.sound good.valid good.plain).1
  change f.Epic at ep
  exact epi ep (p i (A i)) (q i (A i))

/-- Encode and specialize the same job at every available aperture. This
authenticates a slit claim given funding at H. -/
lemma Booked.sees (relay : Relay P.out P.l) (fit : (s.theatre j).FitsScore A k)
    (hq : s.Funded A n s.H k Q)
    (kg : ∀ d, 0 < d → d ≤ s.H → s.glow j y A u (s.mist d k))
    (pos : 0 < d) (le : d ≤ s.H) :
    s.Sees A n pos le (s.glow j y A u) k (Q.push (s.δ (s.H - d))) := by
  have big : s.Matches A n (issue s s.H k) Q :=
    let gl := kg s.H (pos.trans_le le) le_rfl
    decoding_unique b ((funded_issue b fit _).decoded b relay gl gl) (hq.decoded b relay gl gl)
  have all {v} (gl : s.glow j y A u v) :
      s.Decoded A n v (issue s d k) :=
    (funded_issue b fit d).decoded b relay (kg d pos le) gl
  refine ⟨kg d pos le, fun hv => ⟨_, all hv⟩, ?_⟩
  intro v q hv dec
  let p := expand s.wa s.m pos le (issue s d k)
  have p₁ : s.Matches A n (expand s.wa s.m pos le q) p := by
    apply squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le)
      _ (decoding_unique b dec (all hv))
    intro i
    apply div_le_div_of_nonneg_right _ (s.marker_pos n i).le
    exact add_le_add
      (deciphers_wind_gap P.act.A.op (wn_le pos le)
        (X := yearWire s.wa s.m i (A i)) _ _)
      (deciphers_wind_gap P.act.A.op (wn_le pos le)
        (X := yearWire s.wa s.m i (A i)) _ _)
  apply p₁.trans
  apply squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le) _ big
  intro i
  apply div_le_div_of_nonneg_right _ (s.marker_pos n i).le
  rw [show p i (A i) = _ from
    (plateS_wind s.wa s.m (encode s k) 1 pos le i (A i)).symm]
  exact Mor.dist_push_le ..

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
