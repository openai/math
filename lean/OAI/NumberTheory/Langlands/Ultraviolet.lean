module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Diode
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Crop.Crop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell

/-!
# Reverse lighting

Chartering peel and chase in D bare using one-port challenges.

## A successful test case from one trial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Plumb
open Turnip
variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {H : Hedge M} {T : Turnip M}
variable {b : TestCase M D} {p : Petition M} {x : Aglet I} {m : I → Marker}

structure Force (e : Edict M D ι) (H : Hedge M) (T : Turnip M)
    (p : Petition M) (b : TestCase M D) : Prop extends Sun e H T, Checked e H p b.ctx where
  first : H.Legal p.f
  ready : b.Ready H.st H.roles
  yaw : b.caster.tag.yaw = 0

theorem Sun.force [Dendrite] {peel : Prop} (s : Sun e H T) (a : T.Asks H peel p)
    (t : Trial H p x m) :
    ∃ b, Force e H T p b ∧ b.stamp.mark = m ∧ b.caster.text =ᶠ[H.st.U.f] x.w := by
  obtain ⟨d,n,rfl⟩ := Stair.stamped M m (key_usage t)
    (t.mark.mono fun _ h => ⟨h.1,h.2.1⟩)
  let b : TestCase M D := ⟨d,root _ x d.mark⟩
  exact ⟨b, ⟨s,s.check rfl rfl a t, a.f,
    ⟨n,key_usage t,prefix_ok D t,prefix_before D t⟩,rfl⟩, rfl,recover D t⟩

namespace Force
variable (k : Force e H T p b)
include k

lemma context : b.ctx.OK H.st := k.ready.context

lemma fresh : ∀ᶠ i in H.st.U.f, b.Fresh i := k.ready.fresh

lemma apart : apartFrom H.st b.caster.text (lead D p).text :=
  TestCase.caster_apart k.start.use

variable {a c : Grain M.N}

lemma badge (u : Visit e H b.ctx a) :
    Badge H.st (b.caster.sheet M * a.sheet 0).box b.stamp.mark :=
  k.ready.badge (u.grown.parcel 0) u.seen

lemma marked (u : Visit e H b.ctx a) :
    MarkedFee H.st e.head (b.caster.sheet M * a.sheet 0) :=
  ⟨(k.ready.parcel (u.grown.parcel 0) u.seen).free, u.live, _, k.badge u⟩

lemma dyed (adj : H.st.Adjusted) :
    Dyed H.st (b.caster.tag + (lead D p).tag).width
      (together b.caster.text (lead D p).text) b.stamp.mark := by
  have ok : (lead D p).OK H.st H.roles :=
    ⟨⟨k.start.grown.width, Eventually.of_forall fun _ => rfl⟩, k.start.grown.usage⟩
  obtain ⟨ok',inked⟩ := k.ready.inked_term ok k.start.use
  exact ok'.dyed adj (k.station.symm ▸ (k.basic.heading.bright k.start.live).1) inked

lemma arm (u : Visit e H b.ctx a) (w : Visit e H b.ctx c)
    {f : Shoot M a c} (leg : H.Legal f) {r} (rp : Passage.Admits r e) :
    r.pass false (b.ctx.sheet * a.sheet 0) (b.ctx.sheet * c.sheet 0) (f.mx.wl b.ctx.sheet.box) :=
  k.growth k.context rp u w leg

end Force

lemma uses {a c : Grain M.N} {f : Shoot M a c} (leg : H.Legal f) :
    f.mx.Uses H.st.U H.region :=
  leg.supports.mono fun _ h _ _ _ => h

variable {d : Term I D} {c : Challenge M d}
variable {r : Reader M D} {z : Context M D}

def exit (c : Challenge M d) : c.Next where
  idx := .zero
  dest j := Empty.elim j
  map _ j := Empty.elim j

lemma Full.solved (h : Full c r z) : c.Solved r z :=
  le_top.trans h.symm.le

lemma Full.done (h : Full c r z) : (exit c).Exact r z := by
  unfold Challenge.Next.Exact
  intro g f
  have hf : f = 0 := bipro.ext fun j => Empty.elim j
  rw [hf, Mor.ker_zero]
  exact h

lemma reversed (v : Viewer M) (d : Term I D) (g : Pulse M (together d.text p.a.w))
    (y : ∀ j, Shot M (d.sheet M * (brace D p).port j).box) {i}
    (h : v.map ((brace D p).residual d g y ()) i = 0) :
    Reamer.Reversed p d.text v g (y ()) i := by
  let : Subsingleton (brace D p).src := inferInstanceAs (Subsingleton Unit)
  let j : (brace D p).src := ()
  erw [Challenge.residual, v.map_sub, Fintype.sum_subsingleton _ j, sub_eq_zero] at h
  exact h

end Plumb

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
## Reverse lighting
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

open Turnip

structure Prism (β : a.Ballot) (G : I → ℝ) (P : a.Blossom) : Prop where
  pale : a.Pale
  ab : Aboard a.old.st a.office.lamp
  basic : (a.edict β).Basic
  bank : BankZone U a.hedge.region
  verified : ∀ r, a.crew r → r.Verified (a.edict β)
  passage : a.kiosk.passage.Admits (a.edict β)
  lens : ∀ i, Cloud.normalize (a.H i) ≤ Cloud.normalize (G i)
  sprinkles : a.Sprinkles G P
  booster : Booster a.old.st (a.rd.guard a.v G) P
  pollinates : Pollinates (a.edict β) P

namespace Prism
variable {a} {β : a.Ballot} {G : I → ℝ} {P : a.Blossom}
variable (h : a.Prism β G P)

section
open Plumb
variable {T : Turnip a.engine} {b : TestCase a.engine D} {q : Petition a.engine}
variable (k : Force (a.edict β) a.hedge T q b)
include k

lemma star {c : Grain a.engine.N}
    (u : Visit (a.edict β) a.hedge b.ctx c) :
    a.Star b (c.sheet 0) :=
  ⟨(u.lit rfl k.context :), k.marked u, k.badge u⟩

include h

lemma alerts : a.Alerts b a.hedge.region (brace D q) where
  bank := h.bank
  stamp := k.ready.stamp
  fresh := k.fresh
  apart := k.apart
  start := star k k.start
  port _ := star k k.port
  dest _ := star k k.dest
  tall := by
    have eq : (b.caster.tag + (lead D q).tag).yaw = 0 := by
      change _ + (0:D) = 0
      rw [add_zero,k.yaw]
    rw [eq,h.pale.hi]
    exact .cheap (fun _ _ => le_rfl)
  dyed := k.dyed h.ab.toAdjusted
  aim _ := ⟨(k.arm k.start k.dest k.first h.passage).1, uses k.first⟩
  via _ _ := ⟨(k.arm k.port k.dest k.second h.passage).1, uses k.second⟩
  solved r hr := (k.full r k.context (h.verified r hr)).solved
  continuation := ⟨exit _, fun _ j => Empty.elim j,
    fun r hr => (k.full r k.context (h.verified r hr)).done⟩

end

include h

lemma cropper [Dendrite] {green : ∀ {Y}, Coins a.engine Y → Prop}
    (paint : Crop.Palette a.hedge (a.rd.guard a.v G) P green)
    (juicy : (Crop.root a.hedge a.office.toViewer green).Juicy (a.edict β))
    (peel : Prop) :
    Crop.Cropper a.hedge a.office.toViewer (a.rd.guard a.v G) P green peel where
  only _ _ := rfl
  good := a.rd.good _ _ _
  palette := paint
  bloom x m r pink bank := by
    obtain ⟨f,good⟩ := h.booster r bank
    exact ⟨_,good _ _ _ (Crop.bud pink (EventuallyEq.refl ..))⟩
  annual q x m ask trial := by
    obtain ⟨b,k,rfl,ae⟩ := (a.palette_sun h.pale h.basic juicy).force ask trial
    obtain ⟨g,⟨su,og⟩,pg,y,oy,row⟩ := h.sprinkles _ _ _ _ (h.alerts k) 1
    refine ⟨b.caster.text,g,y (),ae,pg,og,su,(oy ()).1.2,(oy ()).1.1,?_⟩
    filter_upwards [row ()] with i hi
    refine Plumb.reversed _ b.caster g y ((a.palette_drip h.pale h.ab).erase _ ?_ hi)
    change b.caster.tag.yaw + (0:D) = 0
    rw [add_zero,k.yaw]

lemma paint : Crop.Palette a.hedge (a.rd.guard a.v G) P (a.edict β).melon :=
  Crop.palette a.office.mask rfl (a.palette_narrower h.lens) h.pollinates

theorem root [Dendrite] : a.Radish β G := by
  refine ⟨_,fun peel => (h.cropper h.paint (fun _ => id) peel).strong,fun r hr setup => ?_⟩
  exact ((a.rawBill β r).thumb_float setup h.basic (h.verified _ hr) (a.palette_float hr) :)

end Prism

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
