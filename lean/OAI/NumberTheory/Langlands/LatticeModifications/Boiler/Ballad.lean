module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Follows.Follow
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift
import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Swim
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-!
# A settled song

One sold sleeve at height H. The two limits cap and base have exact
images as invoice floor and invoice top. They carry verbatim to a new
song with an arbitrary light spectator. Two songs can be paired over a
third if the floors are paid (up to raw trimming).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands
open Mirror Filter Hum
open scoped Ac ENNReal

section

variable {k : Gear} {X Y Z : k.N} (a : k.c.Cut X) (b : k.c.Cut Y)
  (f : Mor (X ⊗ₒ Y) Z) (D E : k.N)

lemma swim (f : Mor (X ⊗ₒ Y) Z) (D E : k.N) :
    k.c.map (Palet.swim f D E) (k.g.rect (k.c.wr a D) (k.c.wr b E)) =
      k.c.wr (k.c.map f (k.g.rect a b)) (D ⊗ₒ E) := by
  rw [Tone.swim_eq, Palet.map_seq, ← k.c.map_wr]
  have step (p : k.c.Cut D) (q : k.c.Cut E) :
      k.c.Moves (k.g.rect (k.g.rect a p) (k.g.rect b q)) (tInterchange ..).hom
        (k.g.rect (k.g.rect a b) (k.g.rect p q)) :=
    (k.g.assoc ..).seq ((Gadget.moves_rect (k.c.moves_aid a)
      ((k.g.assoc ..).inv.seq ((Gadget.moves_rect (k.g.braid p b) (k.c.moves_aid q)).seq
        (k.g.assoc ..)))).seq (k.g.assoc ..).inv)
  rw [k.g.wr_eq, k.g.wr_eq, (step _ _).eq, Gadget.rect_top_top]; rfl

end
section
variable {I : Type} {g : I → Gear} {U : UFrame I} {m : I → ℝ}
    {X Y Z : Wire g}

lemma carry_edge {D : Wire g} (h : Light D) (p q : Cut X) :
    edge U m (carry p D) (carry q D) = edge U m p q :=
  gain_congr _ (.of_forall fun i => by
    change gap ((g i).c.wr (p i) (D i)) ((g i).c.wr (q i) (D i)) = _
    rw [Palet.gap_wr, show (g i).c.rank (D i) = 1 from h i, mul_one])

abbrev blast (f : Pair X Y Z) (a : Cut X) (b : Cut Y) : Cut Z :=
  fun i => (g i).c.map (f i) ((g i).g.rect (a i) (b i))

lemma blast_power (f : Pair X Y Z) (a : Cut X) (b : Cut Y) (D E) :
    blast (Hum.power f D E) (carry a D) (carry b E) =
      carry (blast f a b) (pair D E) :=
  funext fun _ => swim ..

end

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J} {g : J × I → Gear}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {k : ∀ t, Tone.Clef (g t) (C t.2)} {P : Depot J} {v : Viewport U} {d : ℕ}
local notation "R" => V.prod U
local notation "w" => v.outer V

structure Ballad (k : ∀ t, Tone.Clef (g t) (C t.2)) (P : Depot J)
    (V : UFrame J) (v : Viewport U) (d : ℕ) (h u : ℝ) where
  X : Wire g
  s : Sleeve X
  A : Aerial C
  radio : Tone.Radio k (v.outer V) X (A.outer V)
  meter : s.m =ᶠ[(V.prod U).f] radio.meter
  window : BoxWindow V P v A d
  density : window.density = u
  rectangles : Rectangles P v A
  welcome : window.Welcome rectangles
  table : P.Table
  hi : A.Album V v
  dust : A.Album V v
  span : dust.cover ≤ hi.cover
  low : lower h hi.cover ≤ dust.cover
  cap : radio.signal s.cap = radio.watt.play _ dust.cover.val
  base : radio.signal s.base = radio.watt.play _ hi.cover.val
  hears : Exposure rectangles table hi h
  radius : ℝ
  detects : Detects rectangles table hi dust h radius

namespace Ballad

variable {h u : ℝ} (x y z : Ballad k P V v d h u)
  {D E : Wire g}

@[instance_reducible]
def power (hD : Light D) : Ballad k P V v d h u where
  X := pair x.X D
  s := x.s.carryBy D
  A := x.A
  radio := x.radio.power D hD
  meter := by rw [Tone.Radio.meter_power]; exact x.meter
  window := x.window
  density := x.density
  rectangles := x.rectangles
  welcome := x.welcome
  table := x.table
  hi := x.hi
  dust := x.dust
  span := x.span
  low := x.low
  cap := x.radio.eq_power hD x.cap
  base := x.radio.eq_power hD x.base
  hears := x.hears
  radius := x.radius
  detects := x.detects

abbrev watt := x.radio.watt
abbrev flags := x.window.flags x.watt
abbrev floor := x.watt.record w x.dust.cover
abbrev high := x.watt.record w x.hi.cover
abbrev voice := x.radio.voice x.meter

def cost : ℝ := gap x.hi.cover x.dust.cover

lemma floor_le : x.floor ≤ x.high := (x.watt.record_le w ..).mpr x.span

lemma cost_eq : x.cost = gap x.high x.floor := (x.watt.gap_record w ..).symm

lemma lower_le : lower h x.high ≤ x.floor := by
  rw [high, ← x.watt.record_lower]
  exact (x.watt.record_le w ..).mpr x.low

lemma edge_cost : edge R x.s.m x.s.cap x.s.base = ENNReal.ofReal x.cost := by
  rw [← x.voice.cost, x.cost_eq, Snapshot.ofReal_gap]
  exact congrArg₂ _ x.base x.cap

structure Duet (f : Pair x.X y.X z.X) where
  send : Aerial.Sends (x.A.outer V) (y.A.outer V) (z.A.outer V)
  pair : x.window.Pair y.window z.window send
  feed : x.radio.pad.Feeds y.radio.pad z.radio.pad
  sync : x.radio.Matches y.radio z.radio f send feed
  adds : Depot.Table.Adds x.table y.table z.table
  pays : edge R z.s.m (blast f x.s.cap y.s.cap) z.s.cap = 0

namespace Duet
variable {x y z} {f : Pair x.X y.X z.X} (p : Duet x y z f)

@[instance_reducible]
def power (hD : Light D) (hE : Light E) :
    Duet (x.power hD) (y.power hE) (z.power (Tone.Radio.light_pair hD hE))
      (Hum.power f D E) where
  send := p.send
  pair := p.pair
  feed := Tone.Radio.powerFeed hD hE p.feed
  sync := p.sync.power hD hE
  adds := p.adds
  pays := by
    change edge R z.s.m (blast _ (carry x.s.cap D) (carry y.s.cap E))
      (carry z.s.cap _) = 0
    rw [blast_power, carry_edge (Tone.Radio.light_pair hD hE)]
    exact p.pays

abbrev sends := p.send.watt x.watt y.watt z.watt p.feed
abbrev split := p.sends.split w

lemma voice_sends : x.voice.Sends y.voice z.voice f p.split.ram :=
  p.sync.follows.sends x.meter y.meter z.meter

lemma sees : p.split.Sees x.floor y.floor z.floor := by
  have le : z.floor.val ≤ z.voice.stamp (blast f x.s.cap y.s.cap) := by
    rw [show z.floor.val = z.voice.stamp z.s.cap from z.cap.symm,
      ← (elen_faithful _).eGap_eq_zero, z.voice.cost]
    exact p.pays
  unfold SnapSplit.Sees
  rw [show x.floor.val = x.voice.stamp x.s.cap from x.cap.symm,
    show y.floor.val = y.voice.stamp y.s.cap from y.cap.symm]
  exact p.split.ram.out (p.voice_sends _ _ _ (.of_forall fun _ => le_rfl)) le

end Duet
end Ballad
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
