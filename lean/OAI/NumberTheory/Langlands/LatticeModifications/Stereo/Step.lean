module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Focal.FocalShift

/-!
# Advancing an era

A `Step` says a projector comes from tours with a cursor along a series of
annual junctions. This predicate is agnostic to the arithmetic; e.g. it
does not mention who issued a coupon or for what plaque.

`StepLamp` says two radio images of FG coupons following those junctions
match through every band of this projector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

abbrev Tracks {N : Ac.{0}} [Tensor N] (W : I → WireSys N) (Y : J → WireSys N) :=
  ∀ i, (W i).Junction Y

def ValidTracks (b : U.Branch V) (k : Tracks W Y) :=
  ∀ᶠ i in U.f, (k i).Valid (b.over i)

/-- Issues follow the junctions (also when literal sigils may only match eventually). -/
def Flows (b : U.Branch V) (k : Tracks W Y) {r : I → Sigils} {t : J → Sigils}
    (p : Remote S W r) (q : Remote S Y t) :=
  ∀ᶠ i in U.f, ∃ y, (k i).rel (p i) y ∧ ∀ᶠ j in (b.over i).f, y j ≍ q j

variable [Serre.Available.{0}]
    (K : Career s U W) (L : Career s V Y) {b : U.Branch V}

abbrev EraTour (i : I) :=
  Tailor.Tour s (K.studio i).x (K.studio i).v (fun j => (L.studio j).x) (fun j => (L.studio j).v)

abbrev EraCursor {i} (r : EraTour K L i) :=
  Tailor.Cursor s (K.studio i).x (K.studio i).v
    (fun j => (L.studio j).x) (fun j => (L.studio j).v) r

structure Step (P : Projector K.lot L.lot b) (k : Tracks W Y) : Prop where
  plugged : P.Plugged
  valid : ValidTracks b k
  via : ∀ᶠ i in U.f, ∀ hi, ∃ r : EraTour K L i, EraCursor K L r (k i) ∧
    Costume.Tour.Ticket (a := K.m i) (b := L.m) r (P.scope.foot i hi)

def Escapes (b : U.Branch V) :=
  ∀ t : Buoy I B.N.op, t.Valid K.lot → (t.reindex b.base).Valid L.lot

abbrev Sailed {P : Projector K.lot L.lot b} (h : P.Plugged) {t : Buoy I B.N.op}
    (v : t.Valid K.lot) (x : Sb (G K.lot (t.batch K.lot)))
    (y : Sb (G L.lot ((t.reindex b.base).batch L.lot))) :=
  ∀ u : P.Band, Paints h.flash.left (Flash.right b L.lot.H)
    (((t.strip u).place h).total v.holds) x y

/-- Transfer interface for speakers through a Step. -/
structure StepLamp (s : g.Shop) : Prop where
  speak
    {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
    {U : UFrame I} {V : UFrame J}
    {K : Career s U W} {L : Career s V Y} {b : U.Branch V}
    {P : Projector K.lot L.lot b} {k : Tracks W Y} (h : Step K L P k) :
    K.Runs → L.Runs → ∀ {t : Buoy I B.N.op} (v : t.Valid K.lot),
      (t.reindex b.base).Valid L.lot → ∀ p q, Flows b k p q →
          Sailed K L h.plugged v ((K.radio t).speak U p)
            ((L.radio (t.reindex b.base)).speak V q)

variable {K L} {P : Projector K.lot L.lot b} {k : Tracks W Y}

lemma Step.tray (h : Step K L P k) :
    ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, K.tray i = L.tray j := by
  filter_upwards [h.plugged.whole, h.via] with i hi a
  obtain ⟨r, -, hr⟩ := a hi
  exact hr.admits.reaches.mono fun _ hj => hj.2

lemma Step.note (h : Step K L P k) (x y : ℕ) (t : Sticker I) :
    ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f,
      K.note x y t i = L.note x y (t.reindex b.base) j := by
  filter_upwards [h.tray] with i hi
  filter_upwards [hi, b.back i] with j hj he
  subst i
  unfold Career.note Sticker.shipment Sticker.word
  rw [hj]
  rfl

lemma StepLamp.matching (w : StepLamp s) (h : Step K L P k)
    (r : K.Runs) (r' : L.Runs)
    {t : Buoy I B.N.op} (v : t.Valid K.lot) (v' : (t.reindex b.base).Valid L.lot)
    (p : Plaque S → (K.radio t).Cut)
    (q : Plaque S → (L.radio (t.reindex b.base)).Cut)
    (e : ∀ Ω, Flows b k (p Ω) (q Ω)) {y}
    (a : (L.radio (t.reindex b.base)).Says V q y) :
    (K.radio t).Says U p ((K.radio t).ink U p) ∧
    ∀ Ω, Sailed K L h.plugged v ((K.radio t).ink U p Ω) (y Ω) := by
  have := r.ci
  have hit := fun u : P.Band =>
    Radio.matching (K.radio t) U (p := p)
      ((Mic.push (((t.strip u).place h.plugged).total v.holds)).comp
        (Mic.sub h.plugged.flash.left_scales _))
      (Mic.sub (Flash.right_scales b L.lot.H) _)
      (fun Ω => w.speak h r r' v v' _ _ (e Ω) u) y a
  exact ⟨(hit ⟨_, fun _ => id, h.plugged.whole⟩).1, fun Ω u => (hit u).2 Ω⟩

lemma tray_escapes (h : P.Plugged) (e : K.f = L.f)
    (a : ∀ᶠ j in V.f, K.tray (b.base j) = L.tray j) :
    Escapes K L b := by
  intro t v
  constructor
  · change (t.toSticker.reindex _).Focal (L.m.station V L.f)
    rw [← e]
    exact Sticker.Focal.byTray (m := K.m) v.focal b.reindex a
  · exact ((t.strip ⟨_, fun _ => id, h.whole⟩).place h).ok' v.holds

theorem Step.escapes (h : Step K L P k) (e : K.f = L.f) : Escapes K L b := by
  apply tray_escapes h.plugged e
  apply b.eventually_iff.mpr
  filter_upwards [h.tray] with i hi
  filter_upwards [hi, b.back i] with j hj hji
  rw [hji]
  exact hj

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
