module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Flora
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Reissue

/-!
# Joint assay at high width.
Uses joint wage printing and splitting (bu) before reducing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

/-- Joint wide reduction in transverse position. -/
private lemma wide {I α : Type} {M : Machine I} {p q : Lamps M}
    {s : PIT.Station I} {u : Shades p q} (su : u.Sound s) {x : Qty}
    {v : α → ℕ+ → Plate p} {r : α → Plate q}
    (lim : ∀ i, Limit s u (full q) (v i) x (r i))
    (bu : ∀ i a, i ∉ a → OrdLE s x ⊤ (r i ⊔ meet a r)) (a : Finset α) :
    Limit s u (full q) (fun n => meet a (fun i => v i n)) x (meet a r) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact Limit.all su
  | @insert i a hi ih =>
    simp only [meet_insert]
    exact (lim i).inf ih su (bu _ _ hi)

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

namespace Theatre
variable {T : Theatre h U y} {G : Legend.Patch l}
    {α : Type} [Fintype α] {g : Rise l Unit} {z : ℚ}

variable {o : α → Ribbon m.outpost S} {a : α → District g} {x : Qty}

private lemma Split.limit {r} (sp : T.Split z o r x) {e : T.Exposure}
    {s : Score e G a z} (cross : s.Crosses)
    {u : Swatch e} (su : ∀ᶠ i in U.f, (u i).Sound)
    (lim : ∀ k, Limit T.sta u (full _) (s.raw k) x (T.ballot z (o k))) :
    Limit T.sta u (full _) (fun n => s.vigil.raw (s.stack n)) x (T.jointBadge z o) := by
  have lw := wide (s := T.sta) (u := u) su lim sp.bu Finset.univ
  have lj := lw.replace su sp.left sp.right
  intro A m b ε ep
  filter_upwards [lj A m b ε ep] with n h
  filter_upwards [h,s.pay.seen _ _ _ b,cross n] with i w see eq
  rw [eq _ see.1]
  exact w

variable [Serre.Available.{0}] [SprintKit] [WagesLaw]
    {K : Set S.clock.Color} {D : Daylight S}
    (κ : Flora D G h) (press : Press h)
    (setup : T.SetUp)
    (pin : Pinned g T.t T.j) (slot : T.f.slots = {T.j})
    (cam : ∀ k, Campaign (a k) D G T.d T.venue T.F' T.f T.j K)
    (paid : ∀ k, (a k).Paid T.d T.venue T.f T.j K (fun _ => o k))

include κ press setup pin slot cam paid

theorem festival (hz : 0 ≤ z) (sp : T.Split z o (fun k => (a k).rate K) x) :
    T.Festival G a (fun k => (a k).rate K) o z x := by
  refine ⟨sp.live,sp.shown,?_⟩
  intro e s c earned d p le
  have season := κ.seasoned setup
  obtain ⟨hits,cross⟩ := press.run s (s.toBooth.painted season)
  obtain ⟨u,su⟩ := season.swatch e
  have r := s.rises hits fun k =>
    let ⟨_,_,_,cut⟩ := (cam k).sound.hasMint
    (s.piece k).rises pin cut hz
  have limit := sp.limit cross su fun k =>
    let ⟨_,q,live⟩ := sp.live k
    κ.limit setup (cam k) (paid k) q live (s.piece k) su
  have stack := κ.matures setup s.pay sp.shown slot r (s.inside hits) su limit p le
  exact stack.reissue season slot s.pay hits.earns earned

theorem concert
    (hall : ∀ e : T.Exposure, Nonempty (Booth e G))
    (split : ∀ {z}, 0 ≤ z → ∀ᶠ x in Oriel.upper T.f, T.Split z o (fun k => (a k).rate K) x) :
    T.Concert G a (fun k => (a k).rate K) o :=
  let season := κ.seasoned setup
  ⟨season, pin, slot,
    fun k => κ.spring setup (cam k) (paid k),
    hall,
    fun _ _ s => (press.run s (s.toBooth.painted season)).1,
    fun hz => festival κ press setup pin slot cam paid hz,
    fun hz => (split hz).mono fun _ => festival κ press setup pin slot cam paid hz⟩

end Theatre

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
