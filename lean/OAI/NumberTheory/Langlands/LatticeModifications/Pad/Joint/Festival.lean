module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Common
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Exhaustion
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust

/-!
# Shared saturation through horizontal inputs at particular decks

Appointment lemma for PSA Festival.

We use Dawn and Shares via their individual credentials, so the Pulp here
is the one actually used at appointment: the Dawn one can vary, e.g., its seat.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
namespace LatticeModifications.Pad.Joint

open ArithmeticIntersections Arith Supply Emission KH Filigree Solo Moray Wall Filter Inspector _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union PIT
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type} {U : UFrame I} {s : Foyer P I}
  {R : WireSys W.bg.N}
  {D : Daylight S} {r : Reservoir} {c : Census}
  {K : Set S.clock.Color} {j : ℕ} {g : Rise P.l Unit}
  {bare : Pantry g} {M : ι → Pantry g} {v : ι → S.FanMap} {o : ι → Ribbon P.out S}
  {x : Qty} {q z : ℚ} {A : I → Tokens} {n : I → Marker}

/-- Synchronization, whether or not doing the earnings. -/
lemma station (b : s.Brace D r K j bare M v o) :
    Pattern s.deck s.G s.station ∧ s.station.Adjusted :=
  let h : s.m.decks s.deck s.G :=
    ⟨b.act.under.valid, b.act.under.nonempty, b.act.covers, b.act.ok.tray⟩
  ⟨pattern h, Theme.Records.adjusted h⟩

variable [Serre.Available.{0}]

/-- Shared K. Note: each year, A enters *only* via the word that year,
by definition. -/
def saturation (W : Palace S) {R : WireSys W.bg.N}
    (d : Deck U) (f : Face) (x : Qty) (z : ℚ) (opal : W.bg.Opals S R)
    (A : I → Tokens) : EchoScore S I R :=
  elicit W.foundry d A (fun i => daily d f x i (A i)) (fun _ => opal z)

/-- Earnings for the piece at the particular appointment. -/
structure Earnings (s : Foyer P I) (j : ℕ) (a : District g) (rate z : ℚ)
    (x : Qty) (A : I → Tokens) (n : I → Marker)
    (e : R.Emb P.out.sys) (base k : EchoScore S I R)
    {Y : Type} (p : Coffer g Y) (stamp : Y × Lift → EchoScore S I R) : Prop where
  medal : (stage s j).Medal x A n
  mirrors : (stage s j).Mirrors e A (stage s j).plan base
  engages u : Well (o := P.out) a u →
    Engagement (o := P.out) s.deck P.t s.G j rate z (glyph s.deck A) u
  mints n : Well (o := P.out) a (p.mint n)
  panel : Panel (stage s j) e a z A k p stamp
  clip : Panel (stage s j) e a z A (k ⊓ base) p (fun y => stamp y ⊓ base)

/-- Appointment wrapper. `shares` as in Pack.Shares, `cut`, `paid`, `wax`
as in Dawn (`waxOpen`). No rate hypothesis for other pieces here. -/
theorem festival (sa : Sage W D r c) (echo : EchoAPI D c s.wa)
    (b : s.Brace D r K j bare M v o) (i : ι)
    [R.Attained] (e : R.Emb P.out.sys) (base : EchoScore S I R)
    (shares : ∀ᶠ t in s.U.f, ∀ w : Sigils, w ⊆ (s.deck.tray t).sigils →
      w.forget.face ⊆ s.G → e (base t w) = s.m.plan t w)
    (opal : W.bg.Opals S R)
    {Y : Type} (p : Coffer g Y) (stamp : Y × Lift → W.bg.Opals S R)
    (cut : ((M i).district D (v i)).Cut p)
    (paid : ∀ {u}, Berth P.t s.G u s.deck →
      ((M i).district D (v i)).Paid (o := P.out) s.deck (fun _ => P.t) s.G j K
        (fun _ => opal.visit e))
    (wax : ∀ {u}, Berth P.t s.G u s.deck →
      ∀ {y} {A' : I → Tokens},
        (∀ᶠ t in s.U.f, A' t ⊆ (s.deck.kit t).tokens ∧ (A' t).Plain) →
        OpenYear s.deck s.G ((M i).rate D K) y (glyph s.deck A') → 0 < y →
        ∀ m, (stage s j).Waxy y A' (p.mint m) (hear e (fun _ => stamp m y)))
    (rate : q ∈ Set.Ioo 0 ((M i).rate D K))
    (live : XP.Live s.G q x z)
    (pos : 0 < z)
    (h : Broad s.station x A n) :
    Earnings s j ((M i).district D (v i)) ((M i).rate D K) z x A n
      e base (saturation W s.deck s.G x z opal A) p (fun m _ => stamp m z) := by
  let T := stage s j
  let a := (M i).district D (v i)
  let bump := fun t => daily s.deck s.G x t (A t)
  let k := saturation W s.deck s.G x z opal A
  have play := Inspector.play b
  have setup : T.SetUp := play.held (b.clear i).toCove

  have d : T.Medal x A n := echo.medal setup h
  have same : T.Mirrors e A T.plan base := by
    filter_upwards [shares, d.readable] with t s g using (s _ g.1 g.2).symm
  have co := echo.encore setup (sa.campaign b i) (paid play.toBerth)
    (h.frame_daily (station b).2 (station b).1) rate live pos

  have earn : T.EchoEarned a z A (hear e k) := by
    apply co.earns
    refine co.extract e (fun _ => opal z) ?_
    let l : T.Scores := hear e (fun _ => opal z)
    change T.Near (duo A bump) l l
    unfold Theatre.Near Theatre.space
    simp
  have earn' := co.earns _ (clipped_sated (k := k) earn base same)

  have waxy := wax play.toBerth (d.allowed.valid.and d.plain) (d.year live rate.1 rate.2) pos

  refine ⟨d, same, co.engages, earn.lit _ cut,
    panel earn cut waxy, panel earn' cut (fun m => ?_)⟩
  exact d.clip_share rate live (co.engages _ (earn.lit _ cut m)) same (waxy m)

omit [VelocityKit] [Serre.Available] in
/-- Thus for joint prescriptions one can actually use the sup
of the shared scores. -/
lemma hear_sup (e : R.Emb P.out.sys) (L : Finset ι) (f : ι → EchoScore S I R) :
    hear e (L.sup f) = L.sup fun i => hear e (f i) := by
  funext i w
  simp only [hear, Finset.sup_apply]
  exact join_here ..

end LatticeModifications.Pad.Joint
end
end OAI.NumberTheory.Langlands
