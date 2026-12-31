module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.YearSync

/-!
# KH Wage law

Repay displacement debts in any actual shooting. Post the sales record.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}


open Custodian

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
    {v : Stay h.plate U y} {j : ℕ} {R : Province l} {site : Site R}
    {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
    {W : ℝ} {e : I → ℝ} {flap : I → Option Tray}
    {x : Qty} {z : ℚ} {A : I → Tokens} {t : I → Marker}

namespace Canton
variable {standard : Bool}

variable (k : Canton D (c.emblem l) v j site r n a standard) (permit : Permit D c h)
include k permit

/-- Inner debt repayment estimate. -/
lemma fiscal (q : (v.shoot W e flap).Booked v.f)
    (hz : XP.Live v.g a x z) (pos : 0 < z)
    (u : Tier v.d v.g n x A t)
    {ε : ℝ} (ep : 0 < ε) :
    let w := v.shoot W e flap
    let L := R.legend y j
    ∀ᶠ i in U.f,
      let D := (A i).pay
      let p := Spark.wallet w.series (v.inner i) v.T (H.ore S) L D
      ∀ᶠ n in (v.inner i).f,
        gap (proceed m.outpost (w.series n) D (r n z _))
          (p.sticker (holders w.h) ((z : ℝ) • site.e) n) / p.crate.cash n < ε := by
  intro w L
  have zoom : w.z = v.zoom := funext fun i => congrArg Tray.badgeZoom (q.back i)
  obtain ⟨_,pw⟩ := permit.wages
  have wag := pw.wages q
  obtain ⟨_,_,_,sec⟩ := k.secured
  obtain ⟨_,pay,-⟩ := k.pays_final
  let depth := (z : ℝ) * site.D

  filter_upwards [(sec.secures hz pos u).captures (ε/2) (by positivity), k.holds.can,
    wag.episodes, v.d.epoch.eventually_iff.mp (q.deep.eventually (eventually_ge_atTop depth)),
    v.moods u.load u.white, u.allowed.valid, u.plain]
  rintro i owed ⟨t,ft,cl,open_⟩ epc deep mood sub pl D p
  have mood := mood _ (ft.mono v.sub) (cl.mono v.sub)
  have valid : (Terrain.cap m.outpost v.T t w.z D).Valid (v.inner i) := by
    rw [zoom]
    exact mood.lunch.valid
  have listed : Spark.Listed (w.mask i) {j} D := by
    have sl := mood.slots.trans k.slots
    exact ⟨pl.badges (v.valid.tray_names i) sub, Finset.image_nonempty.mp
      (show D.slots.Nonempty from sl.symm ▸ Finset.singleton_nonempty j), sl⟩
  apply return_debt _ _ _ _ h.gears.symm _ (half_pos ep).le (half_lt_self ep) valid
  · apply owed _ _ mood.mild (mood.live k.pos.le hz) mood.fits mood.climate
    · rw [zoom]; exact mood.lot
    · rw [zoom]; exact mood.on
  · exact ((epc _ ⟨cl,ft⟩).results.income L open_ listed).healthy
  · have z0 := Rat.cast_pos (K := ℝ) |>.mpr pos
    refine ⟨fun i => mul_nonneg z0.le (pay.bounds _).1,
      depth, ⟨mul_nonneg z0.le pay.pos.le,?_⟩,
      fun i => mul_le_mul_of_nonneg_left (pay.bounds i).2 z0.le⟩
    filter_upwards [deep] with i hi
    change 1 * _ ≤ (w.run.locker i).c.W
    rw [one_mul]
    exact hi.trans (wag.ground.high i).ge


variable [PrintedKit] [SprintKit]

set_option backward.isDefEq.respectTransparency.types false in
lemma incidence (q : (v.shoot W e flap).Booked v.f)
    (hz : XP.Live v.g a x z) (o : OrdMark (v.test n n) x A t)
    {lit} :
    let w := v.shoot W e flap
    let p := w.period H v.g (R.legend y j) v.t lit
    (p.coin A).Light (((v.award r).panel w.h z).on A)
      ((p.panel ((z : ℝ) • site.e)).on A) := by
  intro w p
  apply tendsto_order.2
  refine ⟨fun b hb => ?_,fun ε ep => ?_⟩
  · filter_upwards [(p.coin A).pos] with i hi
    exact hb.trans_le (div_nonneg (gap_nonneg ..) hi.le)
  rcases hz.nonneg.eq_or_lt with h|pos
  · subst z
    rw [Rat.cast_zero,zero_smul]
    refine .of_forall fun i => ?_
    have top : (p.panel 0).on A i = ⊤ := by
      change reseat (g := w.h.gears i) (v.mac.V i (A i))
        ((p.wallet i (A i).pay).sticker (holders w.h) 0 i) = _
      rw [Register.sticker_zero,Pi.top_apply]
      have lem (X Y) : reseat (g := w.h.gears i) X (⊤ : (w.h i).c.Cut Y) = ⊤ := by
        unfold reseat
        split
        · subst Y; rfl
        · rfl
      exact lem ..
    dsimp only
    erw [top, gap_eq_zero.mpr le_top, zero_div]
    exact ep

  have u := v.test_tier o
  apply v.d.epoch.eventually_iff.mpr
  have f := k.fiscal permit q hz pos u ep
  dsimp only at f
  filter_upwards [f,u.load.receipts v.valid,v.d.epoch.fixed,
    v.d.epoch.eventually_iff.mp (permit.charges u),v.d.epoch.eventually_iff.mp v.tray]
    with i cost receipt fix ok tray
  filter_upwards [cost,receipt.fixed,fix,ok,tray] with n hm hn hf ho ht
  exact lt_of_eq_of_lt (ho.same _ _ (ht.trans (q.back n).symm) _ pos hf
    (congrArg Tokens.pay hn)) hm

theorem salary (slip : Slip h) : Salary v j site r n a where
  target _ _ w _ le := k.target permit w (k.invoice permit slip w _) le
  fee _ _ w z o := k.fee permit z ((v.test_tier o).drop w) _
  incidence q z o := k.incidence permit q z o

end Canton

theorem Permit.post [PrintedKit] [SprintKit]
    (p : Permit D c h) (slip : Slip h) : Post D (c.emblem l) h :=
  fun k => k.salary p slip

end OAI.NumberTheory.Langlands.LatticeModifications.KH

