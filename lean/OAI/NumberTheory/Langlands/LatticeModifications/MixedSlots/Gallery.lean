module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Statics
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Ignis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Supply

/-!
# Supplying mixed-slot statics from a Reservoir

With orientation changes (Turn) and voltages (Ignis) in hand,
assemble statics by the same APIs as ordinary Pressure.
In particular the Lamp price licenses use the very same sale/reserve
geometry, on the full shape.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}


open Wall Campaign
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul


open FieldSetup.Scope.Quake

namespace Stamp

variable (d : Stamp w) (e : d.A.Epoch) (fit : d.Fits w.tags) (X : d.Rig)

private lemma proper (h : Ordnance.Keeper (d.active _ _ fit) (e.cal (d.active _ _ fit) X)
      (d.crop X e.ledger) priceIndex) :
    (d.rules e X).Proper where
  depth_pos := d.positive
  honest := h.honest
  dim := h.dim
  positive := h.positive
  touch := (e.cal (d.active _ _ fit) X).post
  regular := h.regular
  lc := (e.cal (d.active _ _ fit) X).locally
  steady pass := by
    have : Nonempty w.setting.Stone := ⟨w.setting.plaques.diagram Classical.ofNonempty⟩
    exact Model.accepts_steady h.regular pass
  trap pass := Model.accepts_trap h.booklet pass
  all _ g _ he := by
    obtain ⟨T, r, b, u⟩ := h.all_sale g he
    exact ⟨T, ⟨r, b⟩, u⟩
  sel pass d e J eligible _ _ hm he := by
    obtain ⟨T, r, b, u⟩ := h.sel_sale pass d e J eligible hm he
    exact ⟨T, ⟨r, b⟩, u⟩

variable [VoltageAPI] [Sampling.RippleAPI.{0}]
include fit

lemma dossier {Q : Kollege} {H : d.Header} (accept : Q.accept _ _ H)
    (sound : Q.Sound (l.roster w.Slot))
    (sol : Exchange.LocalSolve)
    (pr : ∀ X, (d.rules e X).Proper)
    (auction : ∀ X, Statute.Auction X (d.rules e X))
    (shown : ∀ X g, (d.post X g).Shown) :
    d.Dossier H e := by
  have pay X hx := d.ignis fit accept sound X hx (e.cal (d.active _ _ fit) X)
  refine ⟨fit, sound.valid accept, pr, ?_, auction, ?_⟩
  · intro X hx
    refine ⟨one_pos, H.fee X.cell hx (w.fare w.base), ?_, ?_⟩
    · rw [w.lens_width, w.fare_base]
      exact d.polar_eq ..
    · intro b
      funext x
      obtain ⟨_, rfl⟩ := w.strings_surjective _ x
      exact pay X hx w.base b _
  · intro X hx s
    exact Piece.oriented s sol fit (d.post X) (shown X) (pr X).regular _ (pay X hx s)

end Stamp

open Reservoir
open scoped Flume

variable [Flume] [HaveLocale] [VoltageAPI] [Sampling.RippleAPI.{0}]

theorem gallery (w : Piece l) [ScreenAPI (l.roster w.Slot)]
    {r : Reservoir} (fills : wellspring.Fits r)
    (light : r.Alights)
    (sound : guild.Sound (l.roster w.Slot))
    (sol : Exchange.LocalSolve)
    (shown : ∀ d : Stamp w, d.Fits w.tags → ∀ X g, (d.post X g).Shown) :
    Statics w (w.floor r.min) := by
  have av := w.globe.average
  have supply (d : Stamp w) (h : w.floor r.min ≤ d.floor) :=
    fills.issue d.A w.globe.trace (w.rankOne _) ((w.le_floor ..).trans h) av
  constructor
  · -- models
    refine ⟨⟨w.issue_stamp, ?_, ?_⟩, av, ?_, ?_, ?_⟩
    · intro d h _
      obtain ⟨e, _⟩ := supply d h
      obtain ⟨_, ok⟩ := d.spark
      exact sound.exists_hdr _ _ e.armed e.body _ ok
    · intro d H can k
      obtain ⟨e, _⟩ := supply d can.1
      obtain ⟨X, hx, ge⟩ := (sound.valid can.2.2).toValid.rig e.body k
      exact ⟨X, hx, ENat.natCast_le_natCast.mpr ge⟩
    · exact fun d h => (fills.takes (supply d h).choose_spec).1
    · exact fun d h => (supply d h).imp (fun _ g => (fills.takes g).2)
    · intro d h
      obtain ⟨e, ok⟩ := supply d h
      rw [Stamp.book, ← (fills.takes ok).2]
      exact fills.cloudReadyGlobe w.globe d.A ok
  · -- dossiers
    rintro d H ⟨h, fit, accept⟩
    obtain ⟨e, ok⟩ := supply d h
    refine ⟨e, (fills.takes ok).2, d.dossier e fit accept sound sol ?_
      (fills.auctionGlobe w.globe light d.A ok (d.active _ _ fit)) (shown d fit)⟩
    intro X
    apply d.proper e fit X
    rw [← w.globe.price_weight]
    exact light ok (d.active _ _ fit) X

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
