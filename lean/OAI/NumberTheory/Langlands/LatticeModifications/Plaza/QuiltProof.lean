module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Quilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.RecordChange
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitchback
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-!
# Cutting a joint deck

Stitchback through a larger mask-certified deck; use record-change
compatibility on those same crossings. Geometry unchanged throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ArithmeticIntersections Arith Supply Solo Single Pair DG _root_.CategoryTheory Emission

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

namespace Station

variable {C : Worth.Patch S} {c : Seal.Mode}

private abbrev kiosk (K : Station W U) (c : Seal.Mode) (C : Worth.Patch S) :
    Stall K.star U (Anchor.Plaque S) where
  m := K.recd
  t := K.θ.pair
  σ := K.σ
  c := c
  p := K.P.seat.dials I
  s := fun _ => S.clock.totalDim
  r := K.recipe
  fee q z := C.area z * K.fee q

private lemma window (K : Station W U) (up : c.up)
    (inert : K.star.W.Inert)
    {d z n} (h : K.P.Bond K.t K.θ 1 U d z n C) :
    ((kiosk K c C).change z n).Window := by
  refine ⟨inert, h.sound, up, h.ready, h.active, h.high, ?_⟩
  have e : ((kiosk K c C).change z n).fee =
      (fun q Ω => Almanac.budget (K.fee q) (C.crop Ω)) :=
    funext fun q => funext fun Ω => mul_comm _ _
  rw [e]
  exact h.good

variable {K : Station W U} {D : Daylight S} {r : Wall.Reservoir} {i : K.Pad}

/-- Same joint deck for seeing both comparison arrows as walks:
first get one tile at full sight, then reuse for each face. -/
private lemma tile_steps [Theme.GrowLaw] [W.Installed] [Solo.Desk W]
    [BareLaw] (c : Seal.Mode)
    (hk : K.Site D r) (hi : K.Border i)
    {q} (hj : (K.repad i q).Site D r) :
    ∃ d : Deck U, ∃ z, K.p.RankDeck K.θ.pair.face d z ∧
      ∀ A : Face, A.Nonempty → A ⊆ K.θ.pair.face →
        IsIso (K.approach i c A) ∧
        (bareDepot _ c).Step U (K.star.years I) (K.P.seat.dials I)
          (fun _ => S.clock.totalDim) A i.data K.recd z (K.approach i c A) := by
  classical
  have ground (A : Face) (ne : A.Nonempty) (sub : A ⊆ K.θ.pair.face) :
      (K.star.years I).Ground (U := U) ⊤ (K.P.seat.dials I)
        (fun _ => S.clock.totalDim) (K.p.patch I) A K.P.face :=
    ⟨(hk.viable.duty.dawn U).sunrise _, ne, sub.trans hk.rank.sub⟩
  have g := ground _ hk.rank.ne (Finset.Subset.refl _)
  have fk := hk.fits (Finset.Subset.refl _)
  obtain ⟨z, t⟩ := g.tile (i := i) (hj.fits (Finset.Subset.refl _)) fk
    (by rw [hi.tempo]
        exact ⟨le_rfl, ((⊤ : TempoBand U).valid fk.in_time).separated⟩)
    hi.pal hi.name
  have under := (g.era.under t.station.toLayout).toUnder.mono hk.apt.pal.2
  refine ⟨_, z, ⟨⟨hk.rank.ne, under, ?_⟩, t.station.works⟩, ?_⟩
  · intro a ha
    obtain ⟨b, hb, _, e⟩ := t.station.small a ha
    rw [← e]
    exact hb.1
  intro A ne sub
  have a := ground A ne sub
  have s := a.reuse (hj.fits sub) (hk.fits sub) t t.station.works
  exact ⟨(a.tracks (bareLaw _ c).toBasicLaw).iso s.src s.tgt hi.tempo,
    a.step (bareLaw _ c).toBasicLaw s⟩

variable [Db.Law]

/-- Compare and transfer through a joint deck using its two incidences.
Bond sewing supplies both (1) the joint and repadded bonds
and (2) compatibility of the witness recipes used in record change.
The latter applies to any credentialed recipe, not just the ones
obtained for existence. -/
private lemma transfer [Theme.GrowLaw] [W.Installed] [Solo.Desk W]
    [BareLaw] [RecordChangeAPI]
    (sew : Stay.Stitchback W D)
    (hk : K.Serves D r C) (hi : K.Border i) (ha : K.padApt i) (up : c.up)
    (inert : K.star.W.Inert) :
    (∃ q, (K.repad i q).Serves D r C) ∧
      (∀ q, (K.repad i q).Serves D r C → K.Joined i q c C) := by
  have site (q) : (K.repad i q).Site D r :=
    ⟨hk.fair, hk.viable, hk.attained, ha, hk.ci⟩
  have dummy := site ⟨fun _ _ _ => ⊥⟩
  obtain ⟨d, z, rz, steps⟩ := tile_steps c hk.toSite hi dummy
  obtain ⟨iy, sy⟩ := steps _ K.nonemptyY Finset.subset_union_left
  obtain ⟨ix, sx⟩ := steps _ K.nonemptyX Finset.subset_union_right
  have from_i := sew.hem hk.toSite.scene dummy.rank rz
    ⟨Finset.Subset.refl _, rfl, sx.left.aug.enlarges⟩
  have from_k := sew.hem hk.toSite.scene hk.bond.rank rz
    ⟨Finset.Subset.refl _, rfl, sx.right.aug.enlarges⟩
  obtain ⟨n, bn⟩ := from_k.reuse.mp ⟨_, hk.bond⟩

  have wk := window K up inert hk.bond
  have stock : (kiosk K c C).Stock := ⟨wk.inert, wk.sound, wk.up,
    wk.ready, wk.active, wk.high, wk.good, hk.punch⟩
  have moves (q : K.padSheets i) (b : K.P.Bond K.t K.θ 1 U {i.card} i.data q C) :
      (K.repad i q).Serves D r C ∧ K.Joined i q c C := by
    have a := RecordChangeAPI.step (window K up inert b)
      wk (window K up inert bn) (from_i.cross b bn) (from_k.cross hk.bond bn) sy sx
    exact ⟨⟨⟨site q, b⟩, (a.stock stock).punch⟩, iy, ix,
      fun y' x' y x => a.footprint y' x' y x,
      fun y' x' y x => a.color ix stock y' x' y x⟩

  obtain ⟨q, b⟩ := from_i.reuse.mpr ⟨n, bn⟩
  exact ⟨⟨q, (moves q b).1⟩, fun p h => (moves p h.bond).2⟩

end Station

theorem Quilt.of_stitchback [Db.Law] [Theme.GrowLaw] [W.Installed] [Solo.Desk W]
    [BareLaw] [RecordChangeAPI]
    {r : Wall.Reservoir} {D : Daylight S}
    (sew : Stay.Stitchback W D)
    (inert : ∀ {I : Type} {U : UFrame I} {K : Station W U} {C},
      K.Serves D r C → K.star.W.Inert) :
    Quilt W r D where
  serves hk hi ha :=
    (Station.transfer (c := .direct) sew hk hi ha trivial (inert hk)).1
  joined hk hi hj up :=
    (Station.transfer sew hk hi hj.apt up (inert hk)).2 _ hj

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
