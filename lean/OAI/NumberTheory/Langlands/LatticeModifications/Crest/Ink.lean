module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Libretto
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.DoorPay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Penny
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# The raw receipt imprint

The Clerk prints bare receipts on yearly wire tests that come through a
wide shade. By specializing an ordinary receipt at one sticker we get
the visitor's trace guarantee: the Clerk kernel is killed by every
Era peel-off of the link. This is exact and at **all** positive depths `D`.

Putting this with Clerk pricing we get the Shore sleep guarantee,
and so the overture.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Stereo PIT
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  (z : Shot E S) {p : Lamp z.x.B}

@[expose] def pad (c : p.Cut z.wheel) : p.Cut z.cell :=
  (p.eval.map z.launch).push (p.wr c z.aux)

lemma pad_reduces [ShadeTools] {s : p.Shade (z.x.lamp z.v)} (h : s.Sound)
    {c : p.Cut z.wheel} {q} (r : s.Reduces c q) :
    s.Reduces (pad z c) (z.toss q) := by
  have l := (r.wr h z.aux).push_p h z.launch
  rw [Lamp.wr_eq_fitted _ (z.x.socket z.v).fit h.narrow.rich] at l
  exact l

end

open Supply Author Lander Anchor Almanac Ministry Cuisine.Tide Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S} {s : g.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I} {b : Album h.tape U}
  (r : Persona b (fun _ => a))

variable [Serre.Available.{0}]
namespace Visor

variable {h} (k : Buoy I B.N.op)

@[expose] section

abbrev ink (Ω : Plaque S) (j D : ℝ) (i : I) :=
  pad (z r k i).shot ((slide h b.W (b.e i)).showCut (feesight (link r k Ω j D i)))

abbrev table := (z r k).table U

end

lemma imprint [ShadeTools] (sound : ∀ᶠ i in U.f, (r.shade i).Sound)
    (ok : (table r k).Ok) {j} {R : Plaque S → Result r k}
    (record : ∀ Ω D, 0 < D → ∀ Y : (z r k).Domain,
      (∀ᶠ i in U.f, (r.shade i).Reduces (ink r k Ω j D i) (Y i)) →
      ((table r k).plan.totalIso (table r k).X ok).hom.push (R Ω) ≤
        (table r k).plan.sub _ Y) :
    Trace r k j R := by
  intro Ω D d q read
  change _ ≤ (table r k).vote _
  rw [Table.vote_eq _ ok]
  exact Mor.push_le_iff.mp (record Ω D d (test r k q) (sound.mono fun i hs =>
    pad_reduces (z r k i).shot (s := r.shade i) hs (read i)))

end Visor

namespace Shore

open Visor Cuisine

variable {h} {D : Daylight S} {g' : Oasis.Dial l a} (x : Shore h D g' U)

/-- Receipt trace and pricing give sleep. -/
theorem bed [ShadeTools]
    (z : Quest.Shines x.persona.cab x.persona.curtain g'.j) :
    x.Bed x.scroll := by
  intro k c buyer rate
  have lit : k.toSticker.Lit (Quest.station x.persona.cab) :=
    (x.adm buyer).1.toLit
  have opened := x.lic.pass.approval.toOpen
  have snow := siteSnow g' opened lit.white (opened.low buyer.1)
  let w : ∀ i, (x.b.run.years.machine x.persona.year.m).N i :=
    fun i => (x.b.run.years i).wires (k.aux i)
  have label (i : I) : ((x.b.run.years.machine x.persona.year.m).bench i).rank (w i) =
      g.rank (k.aux i) := h.aligned _
  have sw := stickSwell w rfl lit (c := c) (by simp only [label]; exact rate)
  have d := z.deserves snow sw
  have μ : (fun Ω => c * Quest.fee x.persona.site g'.j k.fare Ω) =
      fun Ω => budget (x.fee k.toSticker) Ω * c := by
    funext Ω
    rw [x.price, mul_comm]
  refine ⟨_, ?_, d.raw_le, ?_, ?_⟩
  · rw [← μ]
    exact z.good.earns snow sw
  · rw [← μ]
    exact d.bound
  · apply imprint _ _ z.fair.down (z.fair.fits sw)
    intro Ω t pos Y red
    refine d.record (z.fair.fits sw) Ω pos.le
      (.word k.bag w) (Receipts.valid_word _ lit.plain) Y ?_
    filter_upwards [red] with i r
    rw [PIT.Plate.claim_word]
    exact r

end Shore

variable {h} {D : Daylight S} {g' : Oasis.Dial l a}

theorem stock_overture [ShadeTools] [Custodian.PrintingKit] [Dust.ChartKit] [Theme.GrowLaw]
    (stock : Stock h) (shine : Sparkles h D g') :
    Overture h D g' :=
  libretto stock fun _ _ _ x => Shore.bed x (shine x)

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
