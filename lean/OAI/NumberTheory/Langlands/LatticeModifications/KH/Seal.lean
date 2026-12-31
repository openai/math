module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.WaxEra
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Title

/-!
# Sealed ribbon on one fleck

Point stamp on any word, yearwise. On any eligible badge epoch
it redeems. Thus the positive yaw room cost equals rent; site soak
pays the raw displacement debt exactly. This gives Fief, once one
has the site.

In fact, the issuance rule here gives Fief on **any** proposal
with era-correct stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}


variable {j : ℕ}

open Terrain

/-- Yearwise point cuts, normalized at zero. -/
def waxSeal (m : Actual B p) (T : I → Terrain l y)
    (φ : Fleck (fun i => (T i).venue) j) (i : I) : Ribbon m.outpost S :=
  fun z w => if z = 0 then ⊥ else signet m.outpost (T i) φ.blot (φ.center i) z w

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
  {T : I → Terrain l y} {φ : Fleck (fun i => (T i).venue) j}
  {t : Terrain l y} {g : Face} {a z : ℚ}
  {u : I → Badge → ℕ} {A : Badges}

omit [VelocityKit] [Wires.ExtensionKit] in
private lemma discharge {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {sites : I → Type} {c : Capsule C sites} {L : Lease c} {d j : ℝ} {v : Viewport U} [U.CI]
    (hc : c.Valid U) (hv : v.Macro) (hd : 0 < d) {Y} (g : L.job.JetCert U j Y)
    (x : (c.sound v).Pic (c.bus v)) (le : x ≤ L.box hc v d j) :
    (elen _).eGap x.val ((c.sound v).sub (fun i => genRed (v.W i) (Y i))) = 0 := by
  have rate : (c.sound v).Rate Y (L.r j) := g.rank
  have box := Lease.hasBox hc hv hd g
  have b : x.val ≤ ((c.sound v).tube v.W Y (j*d)).val :=
    le.trans (box.bound hv hd g)
  exact (elen_faithful _).eGap_eq_zero.mpr (b.trans (rate.le_gen ..))

namespace Permit

variable (k : Permit D c h) (morning : Morning D U T g φ a)
    (on : Terrain.On U g A u) (mild : ∀ b ∈ A, b.exp < 1)
    (fit : Fits A.face t) (climate : Climate U A.face T t)
    (live : XP.Live g a A.width z) (pos : 0 < z)
include k morning on mild fit climate live pos

lemma seal_success :
    (lease m.outpost T t u A φ).Redeemable U z ∧
    (lease m.outpost T t u A φ).Redeems U z
      (fun i => waxSeal m T φ i z (A.withZoom (u i))) := by
  obtain ⟨_,e,d⟩ := morning.morn on mild climate live
  have pay := k.takes fit d ⟨Rat.cast_pos.mpr pos,e⟩
  simp only [waxSeal,ite_eq_right pos.ne']
  exact ⟨pay,signet_redeems pay d.nonempty on.flight⟩


lemma seal_pass :
    Query.Pass U.f (fun i => wax m.outpost (T i) φ.blot (φ.center i) z (A.withZoom (u i)))
      (fun i => waxSeal m T φ i z (A.withZoom (u i))) := by
  obtain ⟨h,p⟩ := k.seal_success morning on mild fit climate live pos
  exact (pass_wax h _).mpr p

variable {x : ∀ i, m.outpost.Cuts S (A.withZoom (u i))}
  (ask : Query.Pass U.f (fun i => wax m.outpost (T i) φ.blot (φ.center i) z (A.withZoom (u i))) x)
include ask

lemma seal_capture {R : Province l} {site : Site R} {K}
    {standard : Bool} (pay : site.Pays K a standard) (soak : φ.Soaked U R site.e)
    (valid : (cap m.outpost T t u A).Valid U)
    (v : Viewport U) (width : ∀ i, v.width i = 1) :
    debt R j valid v ((z : ℝ) • site.e) x = 0 := by
  obtain ⟨_,_,d⟩ := morning.morn on mild climate live
  have := (d.flight.big _ d.nonempty.choose_spec).ci
  obtain ⟨_,lit⟩ := d.firstLight
  have vw : v.Macro := ⟨1,by norm_num,.of_forall fun i => (width i).ge⟩
  have roof := k.bright.roof d.valid d.ordinary d.slots d.native lit vw
  have env := soak.env_le (k.prismatic d.valid) roof (funext width) d.slot_mem
    (Rat.cast_pos.mpr pos) pay.bounds
  have s := k.seal_success morning on mild fit climate live pos
  have earns := ((pass_wax s.1 _).mp ask).1
  exact discharge (L := lease m.outpost T t u A φ) valid vw pay.pos earns
    (displacement R j valid v ((z : ℝ) • site.e)) env

lemma seal_rank :
    Tendsto (fun i => rk (x i) /
        (T i).unit B.gears (A.withZoom (u i))) U.f (𝓝 (φ.blot.rent z)) := by
  have s := k.seal_success morning on mild fit climate live pos
  have rank := ((pass_wax s.1 _).mp ask).1.rank
  have val : (lease m.outpost T t u A φ).r z = φ.blot.rent z := by
    change t.sched.sigma A * _ = _
    simp [Schedule.sigma,Schedule.weight,Schedule.vol,ClockData.vol]
  change Tendsto _ _ (𝓝 ((lease m.outpost T t u A φ).r z)) at rank
  rw [← val]
  apply rank.congr
  intro i
  rw [← prize_unit m.outpost T t]
  rfl

end Permit


omit [QLinear B.N] [Serre.Available] in
private lemma sticker_move (r : I → Ribbon m.outpost S) {f : Filter I} {w w' : I → Sigils}
    (e : w =ᶠ[f] w') :
    Query.Pass f (fun i => wax m.outpost (T i) φ.blot (φ.center i) z (w i))
      (fun i => r i z (w i)) →
    Query.Pass f (fun i => wax m.outpost (T i) φ.blot (φ.center i) z (w' i))
      (fun i => r i z (w' i)) := by
  intro pass n
  filter_upwards [e, pass n] with i hi ok
  rwa [← hi]

lemma Permit.sticker_rank {d : Deck U} (k : Permit D c h)
    (morning : Morning D U T g φ a) (valid : d.Valid) (w : Season.In g T d.epoch)
    {x A} (tier : Load d g x A) (live : XP.Live g a x z) (pos : 0 < z)
    (r : I → Ribbon m.outpost S) (wx : WaxYears d T φ z (fun i => r i z (glyph d A i))) :
    Tendsto (fun i => rk (r i z (glyph d A i)) /
        (T i).unit B.gears (glyph d A i)) U.f (𝓝 (φ.blot.rent z)) := by
  apply tendsto_epoch d.epoch
  filter_upwards [tier.receipts valid,w,morning.epoch d.epoch,wx] with i rec season morn ask
  obtain ⟨_,fit,cl⟩ := (season.mono rec.on.face).limit
  apply (k.seal_rank morn rec.on rec.mild fit cl (rec.live morning.pos.le live) pos
    (sticker_move r rec.paid ask)).congr'
  filter_upwards [rec.paid] with j hj
  rw [hj]

/-- Seal on arbitrary deck. Rank and wax at positive tiers. -/
lemma Permit.seal_era {d : Deck U} (k : Permit D c h)
    (morning : Morning D U T g φ a) (valid : d.Valid) (w : Season.In g T d.epoch)
    {x B'} (tier : Load d g x B') (live : XP.Live g a x z) (pos : 0 < z) :
    WaxYears d T φ z (fun i => waxSeal m T φ i z (glyph d B' i)) ∧
    Tendsto (fun i => rk (waxSeal m T φ i z (glyph d B' i)) /
        (T i).unit B.gears (glyph d B' i)) U.f (𝓝 (φ.blot.rent z)) := by
  suffices hx : WaxYears d T φ z (fun i => waxSeal m T φ i z (glyph d B' i)) from
    ⟨hx,k.sticker_rank morning valid w tier live pos _ hx⟩
  filter_upwards [tier.receipts valid,w,morning.epoch d.epoch] with i r season morn n
  obtain ⟨_,fit,cl⟩ := (season.mono r.on.face).limit
  filter_upwards [r.paid,k.seal_pass morn r.on r.mild fit cl
    (r.live morning.pos.le live) pos n] with j hj p
  rw [hj]
  exact p


lemma Permit.seal_fief {d : Deck U} (k : Permit D c h)
    (morning : Morning D U T g φ a) (valid : d.Valid) (w : Season.In g T d.epoch)
    {R : Province l} {site : Site R} {K} {standard : Bool} (pay : site.Pays K a standard)
    (compact : IsCompact K) (hues : ∀ᶠ i in U.f, ∀ c ∈ g, (T i).colors c ∈ K)
    (soak : φ.Soaked U R site.e) (rent : site.R = fun _ => φ.blot.rent)
    (n : ℕ) (r : I → Ribbon m.outpost S)
    (zero : ∀ i w, r i 0 w = ⊥)
    (mark : ∀ {x b A p}, XP.Live g a x b → 0 < b → Tier d g n x A p →
      WaxYears d T φ b (fun i => r i b (glyph d A i))) :
    Fief D site d T g j a r n standard := by
  refine ⟨morning.pos, morning.slots, morning.ordinary, zero,
    ⟨K,compact,pay,hues⟩, Unit, fun _ => φ, fun _ => r,
    fun _ => morning, ?_⟩
  intro x b W t live pos tier
  have wx := mark live pos tier
  have rank := k.sticker_rank morning valid w tier.load live pos r wx
  refine ⟨?_, fun _ => .of_forall fun _ => le_rfl, ?_, fun _ => wx, ?_⟩
  · rw [rent]
    simpa only [sub_self] using rank.sub_const (φ.blot.rent b)
  · intro ε ep
    refine ⟨{()}, .of_forall fun i => ?_⟩
    rw [Finset.sup_singleton,gap_eq_zero.mpr le_rfl]
    exact mul_nonneg ep.le (unit_pos ..).le
  · intro ε _
    filter_upwards [morning.epoch d.epoch,d.epoch.eventually_iff.mp soak,wx]
      with i morn so ask A z t eni on mild live fit climate valid v width
    exact le_of_eq_of_le
      (k.seal_capture morn on mild (fit.mono on.face) (climate.mono on.face)
        live pos (sticker_move _ eni ask) pay so valid v width)
      zero_le

end OAI.NumberTheory.Langlands.LatticeModifications.KH
