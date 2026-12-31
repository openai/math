module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Jar
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.MapHinge
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.Snack
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Divide

/-!
# Receipts collect on a jar

At epoch (route registered through stock) the rope captures the
target tier upon guarding. Thus the bite lower bound requires
paying at the shelf height h. On the viewport of width 1 this says
that for the resulting receipts, there is a prescribed rate of
increment of image length at fixed width.

This increment passes from epoch to era. Thus even at widths growing
only at era, we can read the length lower bound by delay convexity.
`Jar.collected`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter _root_.Topology Anchor Link
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {n : Cradle l a} {μ ρ : ℝ} {Ω : Plaque S}
    {m : Manifest b n μ}

namespace Jar

variable {p : Provision o l} {mode : Mode (bed n)}
    (J : Jar p m mode Ω ρ) {ι : Type}


abbrev list (ι : Type) := ι × J.rope.grid

abbrev pay {v : I → Venue l (fun _ => a)}
    (c : ι → b.Stall v) (i : J.list ι) :=
  (c i.1).plaint (qfare i.2)

structure Open {v : I → Venue l (fun _ => a)}
    (U : UFrame I) (c : ι → b.Stall v) : Prop where
  time : b.Timed mode J.rope.sketch.H U v
  valid : ∀ i, (c i).Valid U
  guard : J.rope.sketch.Guard U (S.levels (J.rope.tier J.k)) J.Λ c

variable [BT.AptAPI.{0}] [Fintype ι] {r₀ : ℝ}

open scoped Ac

def tally {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [LengthComplete C]
    {V : FB C} (u : J.list ι → Sb (gen C V)) :=
  (Anchor.stack Finset.univ u J.rope.w - Anchor.stack Finset.univ u (J.rope.w - J.h)) / J.h


private lemma round (lt : r₀ < ρ)
    (e : Episode I l a) (one : e.r.s0.sigma e.A = 1)
    (book : e.Booked b m.K m.M)
    (g : e.U.Reindex e.U) (around : m.L.Around m.d J.δ (e.r.reindex g) e.A)
    {c : ι → b.Stall e.r.v} (hc : J.Open e.U c)
    (T : p.f.Round I)
    (G : Stage B.rates o.p I) (eq : G = T.stage S)
    (P : Printer b G e.r e.X e.Y) (iss : P.Issues e.U) :
    ∀ᶠ i in e.U.f, r₀ ≤
      J.tally (fun j => P.sale book.part (J.pay c j) i) / (G.cap e.r e.A).unit i := by
  subst G
  have := book.ci
  have : ∀ i, Subsingleton (Eval (T.C i)) :=
    fun i => p.rigorous.eval_unique (T.has i)
  have h : T.Valid e.r e.U e.A :=
    book.valid.capsule_valid (fun i => p.rigorous.rankLaw (T.has i)) _ _
  let v := Viewport.one e.U
  have hv : ∀ i, v.width i = 1 := fun _ => rfl
  let u := fun j => P.sale book.part (J.pay c j)
  let z := e.pile T v J.rope.w u
  have cov : (e.Surf T h v).Covers z (e.strip v J.k b J.t J.Λ) (fun _ => J.j*J.t) :=
    by
      refine J.rope.capture (P := P) (G := z) (k := J.k) (s := c) (v := v)
        e book hc.time hv (Set.Subset.refl _) hc.valid hc.guard T h iss.offers ?_
      intro i q hq
      let a : J.list ι := (i, ⟨q, hq⟩)
      change e.tube T v J.rope.w (u a) ≤ _
      exact Finset.le_sup (f := fun j => e.tube T v J.rope.w (u j)) (Finset.mem_univ a)
  have bound : J.h * ρ ≤ clip z ⊥ J.h := by
    refine (mul_le_mul_of_nonneg_left J.covered J.pos.le).trans ?_
    have hp := Patch.Nibble.pays J.nibble g T book.valid around h v hv (k := z) (by
      rw [m.fit.base, m.fit.arm, m.fit.speed]
      exact cov)
    rwa [one, one_mul] at hp
  refine (e.c T).span_debt Finset.univ (u := u) hv (fun i => ?_) J.pos bound r₀ lt
  have d : (J.pay c i).Valid e.U := ⟨(hc.valid _).reads, J.rope.fits _ i.2.2, (hc.valid _).nears⟩
  exact ⟨_, e.sale_rate T p.rigorous iss.offers book.part d v⟩

omit [BT.AptAPI] in
private lemma tally_redirect {v w : Sigils} (eq : v = w)
    {x : J.list ι → o.Cuts S w} {y : J.list ι → o.Cuts S v}
    (h : ∀ j, y j = redirect o S v (x j)) : J.tally y = J.tally x := by
  subst v
  rw [show y = x from funext fun j => (h j).trans (changeWord_self ..)]


variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {P : Placard o b T s} {U : UFrame I}
    {c : ι → b.Stall (venues T)}


private lemma epoch {r : Route I} {t : Terrain l (fun _ => a)}
    (st : P.Stock U r t m.L m.d J.δ m.K m.M)
    (hc : J.Open U c) (lt : r₀ < ρ) :
    ∀ᶠ i in U.f, r₀ ≤
      J.tally (fun j => P.sale (J.pay c j) i) / (T i).unit B.gears (s i).w := by
  let e : Episode I l a := ⟨U, r.X, r.Y, r.A, Terrain.land T t r.zoom⟩
  have book : e.Booked b m.K m.M :=
    ⟨st.toRegistered.ci, st.valid, st.part, st.same, st.colors, st.width⟩
  obtain ⟨g, hg, around⟩ := st.around
  let w : e.U.Reindex e.U := ⟨g, tendsto_id.congr' hg.symm⟩
  obtain ⟨_, ⟨_⟩⟩ := p.shine
  let Y : p.f.Round I := { C := fun _ => o.C, D := fun _ => o.vox, has := fun _ => p.has }
  have eq : stage o I = Y.stage S := by
    unfold stage
    rw [p.gears]
  have one : e.r.s0.sigma e.A = 1 := by
    change t.sched.sigma _ = _
    simp [Schedule.sigma, Schedule.weight, Schedule.vol]
  filter_upwards [J.round lt e one book w around (c := c) hc Y _ eq (P.printer r t)
    st.toRegistered.issues, st.route] with i hi he
  refine le_trans hi (le_of_eq (congrArg₂ _ ?_ ?_))
  · apply J.tally_redirect (congrArg Shipment.w he)
    intro j
    exact P.receipt_eq r st.part he _ _ _
  · exact (r.cap_unit o T t _ _).trans
      (congrArg ((T i).unit B.gears) (congrArg Shipment.w he))

lemma debt (hc : J.Open U c) (eq : P.Equipped U m) (lt : r₀ < ρ) :
    ∀ᶠ i in U.f, r₀ ≤
      J.tally (fun j => P.sale (J.pay c j) i) / (T i).unit B.gears (s i).w := by
  obtain ⟨α, L, e, w, hw⟩ := eq _ J.slack
  have v : ∀ᶠ j in L.f, ∀ i, (c i).Valid (e j) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨d, hd, h⟩ := (hc.valid i).nears
    exact (w.mp h).mono fun _ hi => ⟨(hc.valid i).reads, d, hd, hi⟩
  apply w.mpr
  filter_upwards [hw, v, w.mp hc.time, w.mp hc.guard] with j st valid tim gua
  obtain ⟨r, t, h⟩ := st
  exact J.epoch h ⟨tim, valid, gua⟩ lt

lemma collected [U.CI] (eq : P.Equipped U m) (inv : P.Invests U μ)
    (hc : J.Open U c) (inserts : ∀ i, (c i).port.Inside Ω) :
    (∀ j, (J.pay c j).Good U Ω) ∧
    ρ ≤ rk (Finset.univ.sup fun j => P.coupon U (J.pay c j)) ∧
    ∀ W, Tendsto W U.f atTop →
      ρ ≤ rk (Finset.univ.sup fun j => P.couponW U W (J.pay c j)) := by
  have good : ∀ j, (J.pay c j).Good U Ω := fun j =>
    ⟨⟨(hc.valid _).reads, J.rope.fits _ j.2.2, (hc.valid _).nears⟩, inserts _⟩
  have broad (W : I → ℝ) (t : Tendsto W U.f atTop) :
      ρ ≤ rk (Finset.univ.sup fun j => P.couponW U W (J.pay c j)) := by
    apply le_of_forall_lt_imp_le_of_dense
    intro r lt
    have pos := t.eventually (eventually_gt_atTop 0)
    have norm : Tendsto (fun i => (1 - J.rope.w / W i) * r) U.f (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := 1)).sub
        (tendsto_const_nhds.div_atTop (a := J.rope.w) t)).mul_const r
    refine le_of_tendsto_of_tendsto norm (Tariff.Tracks.finset_sup
      (p := fun j => P.saleW W (J.pay c j))
      (fun j _ => (inv.deploys pos).tracks (good j))).tendsto_rk ?_
    filter_upwards [J.debt hc eq lt, t.eventually (eventually_gt_atTop J.rope.w), pos]
      with i bound big positive
    let u := fun j => P.sale (J.pay c j) i
    change _ ≤ Anchor.stack Finset.univ u (W i) / ((T i).unit _ _ * max (W i) 0)
    rw [max_eq_left positive.le, mul_comm _ (W i), ← div_div]
    apply (mul_le_mul_of_nonneg_left bound
      (sub_nonneg.mpr ((div_le_one positive).mpr big.le))).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (stack_delay _ u J.pos big positive)
      (Terrain.unit_pos ..).le
  refine ⟨good, ?_, broad⟩
  obtain ⟨g, hg⟩ := UFrame.CI.exists_tendsto U
  let W : I → ℝ := fun i => g i
  have t : Tendsto W U.f atTop := tendsto_natCast_atTop_atTop.comp hg
  have pos := t.eventually (eventually_gt_atTop 0)
  rw [← rk_reduce pos]
  refine (broad W t).trans (rk_mono (Finset.sup_le fun j hj => ?_))
  rw [← Placard.reduce_coupon inv pos (good j)]
  exact reduce_mono pos (Finset.le_sup (f := fun j => P.coupon U (J.pay c j)) hj)

end Jar
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
