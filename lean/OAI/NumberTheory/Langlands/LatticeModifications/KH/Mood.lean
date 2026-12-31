module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Canton
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Tender

/-!
# Mood of a KH reading

Epoch years of a stationary tier. License the bill by the season's
climate, and the ticket by its badge tests.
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
open Terrain

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma tendsto_epoch {I : Type*} {U : UFrame I} (e : U.Epoch)
    {x : I → ℝ} {a : ℝ} (g : ∀ᶠ i in U.f, Tendsto x (e.inn i).f (𝓝 a)) :
    Tendsto x U.f (𝓝 a) :=
  tendsto_def.mpr fun _ s => e.eventually_iff.mpr (g.mono fun _ ti => ti s)

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
theorem by_difference {I : Type*} {f : Filter I} {u w : I → ℝ} {a : ℝ}
    (h : Tendsto u f (𝓝 a)) (k : Tendsto (fun i => w i - u i) f (𝓝 0)) :
    Tendsto w f (𝓝 a) := by simpa using k.add h

namespace Stay
variable (v : Stay h.plate U y)

abbrev inner := v.d.epoch.inn

abbrev zoom := enlarger v.d

abbrev lot (A : I → Tokens) (i n) := (A i).pay.withZoom (v.zoom n)

structure Mood (x : Qty) (A : I → Tokens) (i : I) (t : Terrain l y) : Prop
    extends Receipt v.d v.g x A i where
  white : v.g.White x
  fits : Fits v.g t
  climate : Climate (v.inner i) v.g v.T t
  earns : Prize m.outpost v.T t (v.inner i) v.zoom (A i).pay
    (fun n => v.plan n (v.lot A i n))


variable {x : Qty} {A : I → Tokens}

lemma moods (a : Load v.d v.g x A) (w : v.g.White x) :
    ∀ᶠ i in U.f, ∀ t, Fits v.g t → Climate (v.inner i) v.g v.T t → v.Mood x A i t := by
  filter_upwards [a.receipts v.valid,
    v.ok.checks _ (by rfl) v.under.nonempty,
    v.d.epoch.eventually_iff.mp a.allowed.valid] with i r q good t ft cl
  have s := r.slots w
  refine ⟨r,w,ft,cl,(pass_iff _ (cl.valid r.on) _).mp ?_⟩
  intro k
  filter_upwards [q k, r.paid, good] with n pass paid ok
  have sub : (A i).pay.withZoom (v.zoom n) ⊆ (v.d.tray n).sigils := by
    rw [zoom, ← paid]
    exact Badges.withZoom_mono ((v.valid.tray_names n).base_sub ok)
  apply pass _ sub
  obtain ⟨_,e⟩ := v.unary
  rw [Ordinary.Single,Badges.forget_withZoom,s,e,Finset.card_singleton]


lemma mood (a : Load v.d v.g x A) (w : v.g.White x) :
    ∀ᶠ i in U.f, ∃ t, v.Mood x A i t := by
  filter_upwards [v.moods a w,v.winter] with i h q
  exact (q.mono v.sub).limit.imp fun t b => h t b.1 b.2

abbrev scale (A : I → Tokens) (n) := v.billUnit n (v.letters A n)
lemma scale_pos (A n) : 0 < v.scale A n := unit_pos ..

abbrev dye (A : I → Tokens) (n) := (v.T n).sched.pigment (v.letters A n).forget

lemma swatch (a : Load v.d v.g x A) : Tendsto (v.dye A) U.f (𝓝 (v.pigment x)) := by
  let z : I → v.g → ℝ := fun i c => ((A i).pay.width c : ℝ)
  have hz : Tendsto z U.f (𝓝 (fun i => (x i : ℝ))) :=
    tendsto_pi_nhds.mpr fun c =>
      (Rat.continuous_coe_real.tendsto _).comp (tendsto_pi_nhds.mp (a.pay_width v.valid).tendsto c)
  refine ((v.climate.mono v.sub).paint hz).congr' ?_
  filter_upwards [a.receipts v.valid] with i h
  rw [dye,Visit.letters,h.cash,Badges.forget_withZoom]
  exact Schedule.paint_width _ h.on.face

variable {v}

namespace Mood

variable {i : I} {t : Terrain l y}
    (r : v.Mood x A i t)
include r

lemma slots : (A i).pay.slots = v.g.slots := r.toReceipt.slots r.white

lemma lot : ∀ᶠ n in (v.inner i).f, v.letters A n = v.lot A i n := r.paid

lemma valid : (land v.T t v.zoom).Valid (v.inner i) (A i).pay := r.climate.valid r.on

lemma lunch : Lunch m.outpost v.T t (v.inner i) v.zoom (A i).pay :=
  h.income r.climate r.fits r.on
    (Finset.image_nonempty.mp (r.slots.symm ▸ v.nonempty.image _ : (A i).pay.slots.Nonempty))

lemma wage :
    Tendsto (fun n => rk (v.plan n (v.letters A n)) / v.scale A n)
      (v.inner i).f (𝓝 (t.sched.harvest (A i).pay)) := by
  obtain ⟨_,hs⟩ := v.unary
  have p := r.lunch.paid (by rw [r.slots,hs,Finset.card_singleton])
  have w := r.earns.tendsto p.lower (.of_forall (Terrain.cap ..).unit_pos)
  apply w.congr'
  filter_upwards [r.lot] with n hn
  rw [prize_unit, scale, hn]
  rfl

lemma paint :
    Tendsto (v.dye A) (v.inner i).f (𝓝 (t.sched.pigment (A i).pay)) := by
  refine (r.climate.pigment r.on.face).congr' ?_
  filter_upwards [r.lot] with n hn
  rw [dye, hn, Stay.lot, Badges.forget_withZoom]

end Mood

lemma earnings {R : Province l} (q : R.Honest)
    (a : Load v.d v.g x A) (w : v.g.White x) :
    Tendsto (fun n => rk (v.plan n (v.letters A n)) / v.scale A n)
      U.f (𝓝 (R.O.gross (v.pigment x))) := by
  have c : Continuous R.O.gross := q.sound.gross_continuous
  apply by_difference
    ((c.tendsto _).comp (v.swatch a))

  apply tendsto_epoch v.d.epoch
  obtain ⟨_,s⟩ := v.unary
  filter_upwards [v.mood a w]
  rintro i ⟨t,r⟩
  have le := (c.tendsto _).comp r.paint
  rw [q.harvest _ (r.slots.trans s)] at le
  simpa only [sub_self] using r.wage.sub le

end Stay

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
  {v : Stay h.plate U y} {A : I → Tokens} {m' : I → Marker}

namespace Permit

variable (z : Permit D c h)
include z

lemma gross [PrintedKit] [SprintKit] {R : Province l} (q : R.Honest)
    {x b} (a : Tier v.d v.g b x A m') (W : I → ℝ) :
    Tendsto (plateQuote v.sta (⊤ : PIT.Plate (v.lamps W)) ⊥ A m')
      U.f (𝓝 (R.O.gross (v.pigment x))) := by
  refine (Stay.earnings q a.load a.white).congr' ?_
  filter_upwards [z.charges a] with i g
  rw [v.quote,Stay.scale, ← g.agree, ← g.normalize]
  congr 1
  have e := h.capital.validate (h.plate.views W i) g.sound g.valid g.plain
  refine (h.capital.voucher_fare (h.plate.views W i) _ _).symm.trans ?_
  erw [← e.2, ← Mor.pull_bot, ← Mor.gap_gc, Mor.push_top, Mor.epic_iff_range.mp e.1]
  rfl

end Permit

namespace Canton
variable {standard : Bool}
variable {H' : Legend.Patch l} {j : ℕ} {R : Province l} {site : Site R}
    {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
    (k : Canton D H' v j site r n a standard)
include k

lemma rank {x z} (l : XP.Live v.g a x z) (u : Tier v.d v.g n x A m') :
    Tendsto (fun i => rk (r i z (v.letters A i)) / v.scale A i)
      U.f (𝓝 (site.fare v.g v.t x z)) := by
  obtain ⟨_,p,-⟩ := k.pays_final
  rcases l.nonneg.eq_or_lt with e|e
  · subst z
    simp only [k.zero,rk_bot, zero_div,Site.fare,Rat.cast_zero,p.zero]
    exact tendsto_const_nhds
  · obtain ⟨_,_,_,s⟩ := k.secured
    exact by_difference
      ((p.cont.tendsto _).comp ((v.swatch u.load).prodMk_nhds tendsto_const_nhds))
      (s.secures l e u).rank

end Canton
end OAI.NumberTheory.Langlands.LatticeModifications.KH
