module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel
public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
Multilateral upgrade. Delivery of a single ordinary horizontal
*recipe*, specializing to literal point-generated horizontal receipts
at every booked buyer.

* Consulate: table S, wire seat W, rows R, minted footprint roster M.
* Funded: low assumptions, as well as Campaign premises.
* Grant: our deliverable.
* Envoy: existence API.

This is an interface file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open _root_.Filter Supply KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {R M : Type}

structure Consulate (S : FieldSetup F) (W : WireSys B.N) (R M : Type) where
  X : Col → S.clock.Color
  hot : R → Set Col
  o (r : R) : Outpost B
  turn (r) : W.Emb (o r).sys
  l (r) : S.Scope (o r).p
  rise (r) : Rise (l r) Unit
  floor (r) : District (rise r)
  coffer (r) : Coffer (rise r) M
  hue : Lift → S.clock.Color

namespace Consulate

variable (s : Consulate S W R M)

abbrev gem (r) := (s.coffer r).gem

def Hot (r : R) (f : Face) : Prop := ∀ c ∈ f, c ∈ s.hot r

/-- Through the hot face at the original palette. -/
def Branded (r : R) (f : Face) {y} (t : Terrain (s.l r) y) : Prop :=
  s.Hot r f ∧ ∀ c ∈ f, t.colors c = s.X c ∧ t.side c = false

def swatch (f : Face) (u : Lift) (c : Col) : S.clock.Color :=
  if c ∈ f then s.X c else s.hue u

/-- Low test magazine: ordinary face plus one hue, repeated off the face. -/
def shop (r : R) (f : Face) (u : Lift) : Terrain (s.l r) (fun _ => (s.rise r).y ()) :=
  ⟨s.swatch f u, fun _ => false, ⟨fun _ => (peak (s.rise r)).tag⟩⟩

abbrev post (r : R) (f : Face) (u : Lift) := Mission.stationary (s.turn r) (s.shop r f u)
abbrev run (I : Type) (r : R) (f : Face) (u : Lift) :
    Mission.Run (fun _ : I => W) (s.o r) (s.l r) (fun _ => (s.rise r).y ()) :=
  fun _ => s.post r f u

/-- Low. Common *ordinary* saturation for each single-slot badge word,
    on the through-palette and on the one-color extensions. -/
def Hydrated (r r' : R) (f : Face) (u : Lift) (hub : Col) : Prop :=
  ∀ {I} {U : UFrame I} {A : Badges} {z}, A.slots = {hub.1} →
    Terrain.On U (insert hub f) A z → (∀ b ∈ A, b.exp < 1) →
    ∃ x, (s.run I r f u).Wins U (s.shop r f u) z A x ∧
      (s.run I r' f u).Wins U (s.shop r' f u) z A x

/-- Low. Pulse reaches through unary station on the enlarged palette. -/
def Hears (r : R) (f : Face) (u : Lift) (hub : Col) (m : M)
    {t} (φ : Broadcast S B W (insert hub f) t) : Prop :=
  ∃ x : (peak (s.rise r)).Pair,
    x.string false = (s.gem r).pose m ∧ x.label = ((s.gem r).foot m).base ∧
    ∃ D, φ.Screen (s.post r f u) (fun _ _ => x) D

structure Funded (D : Daylight S) (H : ∀ r, Legend.Patch (s.l r)) : Prop where
  leg : Nonempty S.Leg
  finite : Finite R
  countable : Countable M
  sound (r) : (s.floor r).Sound D (H r)
  cut (r) : (s.floor r).Cut (s.coffer r)
  mask (r r' m) : @Eq (Jordan (Offset.Haar S.n F S.b))
    ((s.gem r).foot m).mask ((s.gem r').foot m).mask
  native (r u i) : (s.coffer r).thrum.w u i = slack u * S.clock.speed (s.hue u) i
  fits (r : R) (f : Face) (u : Lift) : s.Hot r f → ∀ g, Terrain.Fits g (s.shop r f u)
  low {r r'} {f : Face} {j} (u) : f.slots = {j} → s.Hot r f → s.Hot r' f →
    ∃ hub : Col, hub.1 = j ∧ s.swatch f u hub = s.hue u ∧
      s.Hydrated r r' f u hub ∧
      ∀ m, ∃ t φ, s.Hears r f u hub m (t := t) φ ∧ s.Hears r' f u hub m φ

/-- The receipt paid by every buyer it reaches, booked back to
    a common coffer of mint point-receipts. -/
structure Grant (D : Daylight S) (H : ∀ r, Legend.Patch (s.l r))
    (v : B.Opals S W) (k : M × Lift → B.Opals S W) : Prop where
  made (b w) : ∃ L : Finset (M × Lift), v b w = L.sup fun m => k m b w
  zero (w) : v 0 w = ⊥
  paid (r) {I : Type} {U : UFrame I} {y} {d : Deck U}
    {T : I → Terrain (s.l r) y} {F' f j C} :
    (∀ᶠ n in U.f, s.Branded r f (T n)) →
    Campaign (s.floor r) D (H r) d T F' f j C →
      (s.floor r).Paid d T f j C (fun _ => v.visit (s.turn r)) ∧
      ∀ {P} {b : Gallery P}, (s.floor r).Shows (H r) b → ∀ u,
        Endowed D ((s.floor r).site b u) d T f j ((s.floor r).rate C)
          (fun _ => v.visit (s.turn r))
          (fun m => ((s.coffer r).mint m).fleck T j)
          (fun m _ => (k m).visit (s.turn r)) 3

end Consulate

def Envoy (D : Daylight S)
    (H : ∀ {p} (l : S.Scope p), Legend.Patch l)
    (good : ∀ (o : Outpost B), S.Scope o.p → Prop) : Prop :=
  ∀ {W : WireSys B.N} [W.Attained] [W.Independent] {R M : Type}
    (s : Consulate S W R M), (∀ r, good (s.o r) (s.l r)) →
    s.Funded D (fun r => H (s.l r)) → ∃ v k, s.Grant D (fun r => H (s.l r)) v k

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
