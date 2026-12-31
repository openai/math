module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Bump

/-!
# Echo medals

To assay at widths converging even from below, we use a little
slack in liveness, i.e., on the yaw versus width inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Filter Filigree
open scoped _root_.Topology
set_option autoImplicit false

variable {I : Type} {U : UFrame I} {f : Face} {x : Qty} {y : I → Qty}
namespace EchoFace

lemma white (w : f.White x)
    (t : Tendsto y U.f (𝓝 x))
    (s : ∀ᶠ i in U.f, f.supports (y i))
    (p : ∀ᶠ i in U.f, 0 ≤ y i) : ∀ᶠ i in U.f, f.White (y i) := by
  have h : ∀ᶠ i in U.f, ∀ r ∈ f.slots, ∃ k, 0 < y i (r, k) := by
    refine (eventually_all_finset ..).mpr ?_
    intro r hr
    obtain ⟨k, hk⟩ := w.positive r hr
    filter_upwards [(tendsto_pi_nhds.mp t (r, k)).eventually (lt_mem_nhds hk)]
      with i hi using ⟨k, hi⟩
  filter_upwards [s, p, h] with i hi hi' hi'' using ⟨hi, hi', hi''⟩

lemma live {q q' z : ℚ} (l : XP.Live f q x z) (p : 0 < q) (lt : q < q')
    (t : Tendsto y U.f (𝓝 x)) (w : ∀ᶠ i in U.f, f.White (y i)) :
    ∀ᶠ i in U.f, XP.Live f q' (y i) z := by
  by_cases h : 0 < ∑ c ∈ f, x c
  · have trend : Tendsto (fun i => XP.cap f q' (y i)) U.f (𝓝 (XP.cap f q' x)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun c _ => tendsto_pi_nhds.mp t c)
    filter_upwards [w, trend.eventually (lt_mem_nhds (l.le.trans_lt
        (mul_lt_mul_of_pos_right lt h)))] with i hi hcap
    exact ⟨hi, l.nonneg, hcap.le⟩
  · have z0 : z ≤ 0 :=
      l.le.trans (mul_nonpos_of_nonneg_of_nonpos p.le (not_lt.mp h))
    filter_upwards [w] with i hi
    exact ⟨hi, l.nonneg, z0.trans (mul_nonneg (p.trans lt).le
      (Finset.sum_nonneg fun _ _ => hi.nonneg _))⟩

variable {d : Deck U} {A : I → Tokens}

lemma order (r : ∀ᶠ i in U.f, KH.Receipt d f (A i).width A i)
    (pay : Tendsto (fun i => (A i).pay.width) U.f (𝓝 x)) :
    ∃ C, ∀ᶠ i in U.f, qty (glyph d A i).forget ≤ C := by
  have t : Tendsto (fun i => ∑ c ∈ f, (A i).pay.width c) U.f (𝓝 (∑ c ∈ f, x c)) :=
    tendsto_finsetSum _ fun c _ => tendsto_pi_nhds.mp pay c
  obtain ⟨q, hq⟩ := exists_gt (∑ c ∈ f, x c)
  refine ⟨q, ?_⟩
  filter_upwards [r, t.eventually (gt_mem_nhds hq)] with i hi le
  rw [hi.cash, Badges.forget_withZoom, qty_eq _ hi.on.face]
  exact_mod_cast le.le

-- as in KH.Load.pay_width
lemma pay (a : Allowed U d.kit f A) (p : ∀ᶠ i in U.f, (A i).Plain)
    (t : Tendsto (fun i => (A i).width) U.f (𝓝 x)) (v : d.Valid) :
    Tendsto (fun i => (A i).pay.width) U.f (𝓝 x) := by
  exact tendsto_pi_nhds.mpr fun c => Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr <|
    v.pay (a.valid.and p) c
      (Rat.isEmbedding_coe_real.tendsto_nhds_iff.mp (tendsto_pi_nhds.mp t c))

end EchoFace
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} {g : Rise l Unit}

open Pad
namespace Theatre
variable {T} {x : Qty} {A D : I → Tokens} {n : I → Marker}

lemma convert_allowed (e : T.SetUp)
    (a : Allowed U T.sta.K T.f A) : Allowed U T.d.kit T.f A := by
  refine ⟨?_, a.fits⟩
  filter_upwards [a.valid, e.stay.kit] with i hi hk
  change T.sta.K i = T.d.kit i at hk
  rwa [← hk]

lemma ticker_vacancy (e : T.SetUp) (fr : Pad.Frame T.sta x A D n) :
    Ticker T.d T.f D :=
  ⟨convert_allowed e fr.tender.allowed,
    fr.paid.mono fun _ h => h.1,
    fr.paid.mono fun _ h => h.2⟩

lemma Medal.tick (g : T.Medal x A n) : Ticker T.d T.f A :=
  ⟨g.allowed, g.plain, g.white⟩

lemma Medal.live (g : T.Medal x A n)
    {q q' z : ℚ} (l : XP.Live T.f q x z) (p : 0 < q) (lt : q < q') :
    ∀ᶠ i in U.f, XP.Live T.f q' (A i).width z :=
  EchoFace.live l p lt g.trend g.white

variable {L : Daylight S}

private lemma medal_core (β : Bump L h) (e : T.SetUp) (a : Ticker T.d T.f A)
    (t : Tendsto (fun i => (A i).width) U.f (𝓝 x))
    (m : ∀ᶠ i in U.f, (T.d.kit i).Marked (A i) (n i) ∧ (n i).slots = T.f.slots) :
    T.Medal x A n := by
  have v : T.d.Valid := e.stay.valid
  have pay := EchoFace.pay a.allowed a.plain t v
  have r := a.receipts v
  have slots := r.mp (a.white.mono fun i hi h => h.slots hi)
  have tk {q q' z} (l : XP.Live T.f q x z) (p : 0 < q) (lt : q < q') :
      ∀ᶠ i in U.f,
        Filigree.Ticket (T.d.epoch.inn i) T.f q' z (glyph T.d A) (A i).pay (enlarger T.d) := by
    filter_upwards [r, EchoFace.live l p lt t a.white] with i h k
    exact ⟨h.paid, h.on, h.mild, h.live (p.trans lt).le k⟩
  refine ⟨e, a.allowed, a.plain, a.white, t, pay, r, slots, e.stay.word_marker,
    (β e.stay).unit a _ m, ?_, fun l => tk l⟩
  intro q q' z l p lt
  exact ⟨EchoFace.order r pay, (tk l p lt).mono fun i hi => ⟨_, _, hi⟩⟩

lemma echo_medal (β : Bump L h) (e : T.SetUp) (a : Broad T.sta x A n) :
    T.Medal x A n := by
  have w := EchoFace.white a.white a.tendsto a.current a.nonneg
  refine medal_core β e ⟨convert_allowed e a.allowed, a.plain, w⟩ a.tendsto ?_
  filter_upwards [a.marked, e.stay.kit] with i hi hk
  change T.sta.K i = T.d.kit i at hk
  rwa [← hk]

lemma echo_medal_strict (β : Bump L h) (e : T.SetUp) (a : OrdMark T.sta x A n) :
    T.Medal x A n := by
  have k : Tier T.d T.f 5 x A n := e.stay.tier a
  have t := k.load.width
  refine medal_core β e ⟨k.load.allowed, k.load.plain, ?_⟩ t.tendsto k.marked
  exact EchoFace.white k.white t.tendsto t.current
    (t.le.mono fun _ h => k.white.nonneg.trans h)

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
