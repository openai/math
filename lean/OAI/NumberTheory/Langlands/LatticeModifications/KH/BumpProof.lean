module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Bump
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.KH.IssuerMesh
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing

/-!
# Moving an individual wax appointment

Same epoch mechanism as Fuse; we have no width margin if widths
move, but can issue licenses with an epoch-dependent width. Also
applies on increments shrinking to zero width.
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

variable {v : Stay h.plate U y} {A C T : I → Tokens}

-- Stay.moods with variable width.
private lemma moods (a : Ticker v.d v.g A) :
    ∀ᶠ i in U.f, ∀ t, Fits v.g t → Climate (v.inner i) v.g v.T t →
      v.Mood (A i).width A i t := by
  filter_upwards [a.receipts v.valid, a.white,
    v.ok.checks _ (by rfl) v.under.nonempty,
    v.d.epoch.eventually_iff.mp a.allowed.valid] with i r w q good t ft cl
  have s := r.slots w
  refine ⟨r,w,ft,cl,(pass_iff _ (cl.valid r.on) _).mp ?_⟩
  intro k
  filter_upwards [q k, r.paid, good] with n pass paid ok
  have sub : (A i).pay.withZoom (v.zoom n) ⊆ (v.d.tray n).sigils := by
    rw [Stay.zoom, ← paid]
    exact Badges.withZoom_mono ((v.valid.tray_names n).base_sub ok)
  apply pass _ sub
  obtain ⟨_,e⟩ := v.unary
  rw [Ordinary.Single,Badges.forget_withZoom,s,e,Finset.card_singleton]

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
    {j : ℕ} {φ : Fleck (fun i => (v.T i).venue) j} {a z : ℚ}

namespace Permit

open CategoryTheory.Langlands

variable (P : Permit D c h)
include P

-- Like Stay.unit; marker fixed through enlargement.
private lemma ticker_unit [SprintKit] (t : Ticker v.d v.g A) (n : I → Marker)
    (ok : ∀ᶠ i in U.f, (v.d.kit i).Marked (A i) (n i) ∧ (n i).slots = v.g.slots) :
    ∀ᶠ i in U.f, v.sta.unit n i = (B.fuel S).ribbon (glyph v.d A i) *
      (v.T i).unit B.gears (glyph v.d A i) := by
  have depot := Deposited.of_season (show 0 < (B.fuel S).d from P.dim) v.winter v.under
  filter_upwards [card_match_unit (v.fueled P.plate_warm) v.ok, depot.aligned,
    t.allowed.valid, ok, t.plain, t.receipts v.valid, t.white]
    with i match_unit aligned sub marked plain fee white
  have badges := plain.badges (v.valid.tray_names i) sub
  apply (match_unit _ (marked.1.subset.trans sub)).trans
  rw [fee.cash,Terrain.unit_withZoom,
      ← aligned.sorted.marked marked.1 badges ((fee.slots white).trans marked.2.symm)]
  exact aligned.unit rfl badges

section

variable (morn : Morning D U v.T v.g φ a) (pos : 0 < z)
include morn pos

private lemma shifts_ticker {k} (w : StickerJob v φ a z A k) :
    ∀ᶠ i in U.f, ∀ t, Fits v.g t → Climate (v.inner i) v.g v.T t →
      v.Shift φ (A i).width z A i t := by
  filter_upwards [moods w.toTicker, morn.epoch v.d.epoch, w.live] with i d m l t f c
  exact P.shift (d t f c) m l pos

private lemma wins {k} (w : StickerJob v φ a z A k) :
    Tendsto (fun i => rk (k i) / v.billUnit i (v.letters A i)) U.f (𝓝 (φ.blot.rent z)) ∧
    v.Soft k (v.unfoldYear v.plan A) := by
  obtain ⟨k,rfl⟩ := Stay.extend_labels _ k
  constructor
  · apply tendsto_epoch v.d.epoch
    filter_upwards [w.wax,w.toTicker.receipts v.valid,v.winter,w.live,morn.epoch v.d.epoch]
      with i ask rec season live mr
    obtain ⟨_,f,c⟩ := ((season.mono v.sub).mono rec.on.face).limit
    apply (P.seal_rank mr rec.on rec.mild f c (rec.live morn.pos.le live) pos
      (x := fun n => k n _) ?_).congr'
    · filter_upwards [rec.paid] with j hj
      rw [← hj]
    · intro d
      filter_upwards [ask d, rec.paid] with j paid hj
      rw [← hj]
      exact paid
  · apply tendsto_epoch v.d.epoch
    filter_upwards [P.shifts_ticker morn pos w, v.winter, w.wax] with i d s ask
    obtain ⟨_,f,c⟩ := (s.mono v.sub).limit
    exact (d _ f c).wins k ask v.plan (d _ f c).strong

private lemma fuse {k j'} (w : StickerJob v φ a z A k)
    (c : Ticker v.d v.g C) (e : StickerJob v φ a z T j')
    (cat : ∀ᶠ i in U.f, CatWords (A i) (C i) (T i)) :
    Tendsto (fun i => gap (j' i) (widen m.outpost (v.letters C i) _ (k i)) /
      v.billUnit i (v.letters T i)) U.f (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Stay.extend_labels _ k
  obtain ⟨j',rfl⟩ := Stay.extend_labels _ j'
  apply tendsto_epoch v.d.epoch
  filter_upwards [v.winter, P.shifts_ticker morn pos w, moods c, P.shifts_ticker morn pos e,
    cat,w.wax,e.wax] with i winter ma mc mt cat wa wt
  obtain ⟨t,f,cl⟩ := (winter.mono v.sub).limit
  have a := ma t f cl
  have b := mc t f cl
  have r := mt t f cl
  have zero : (v.lease φ t C i).job.Strong (v.inner i) 0 (fun _ => ⊥) := by
    intro ε hε
    apply Eventually.of_forall
    intro j
    filter_upwards [eventually_ge_atTop 0] with d hd s _
    apply le_trans (gap_anti_right bot_le _)
    rw [gap,inf_bot_eq,Sb.rk_bot,rk_genRed, zero_mul,max_self,zero_mul,sub_zero]
    exact mul_nonneg (mul_nonneg hε.le
      ((Terrain.cap m.outpost v.T t v.zoom (C i).pay).mass_pos _).le) hd
  have sa := (a.wax_iff k).mp wa
  have strength := mesh_strong m.outpost v.T t v.zoom φ cat.pay
    (by simp [a.toMood.slots,morn.slots]) (by simp [b.slots,morn.slots])
    a.lunch.valid b.lunch.valid (Rat.cast_nonneg.mpr pos.le) le_rfl sa.2 zero
  rw [add_zero] at strength
  apply (r.achieves j' wt _ strength).congr'
  filter_upwards [a.lot,b.lot,r.lot] with n a b c
  erw [a,b,c,knit_eq, TensorPP.lcyl_bot, sup_bot_eq]
  rfl

end

theorem working_bump [SprintKit] : Bump D h :=
  fun _ => ⟨P.ticker_unit,fun m p w => P.wins m p w,fun m p w c e => P.fuse m p w c e⟩

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH
