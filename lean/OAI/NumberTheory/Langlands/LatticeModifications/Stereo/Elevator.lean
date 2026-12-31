module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Resonating through enlargement

Match speakers when the same era studio operates at a larger vault.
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

namespace Career

abbrev extend (K : Career s U W) (f : Face) (m : (B.theme S W).Records) :
    Career s U W :=
  ⟨K.studio,m,f⟩

variable [Serre.Available.{0}]

abbrev Up (K : Career s U W) (f : Face) (m : (B.theme S W).Records)
    (wide : Qty → Prop) (x : K.Draft) (y : (K.extend f m).Draft) :=
  RiseSails (x := K.years) (U := U) (m := K.m) (n := m) (F := K.f) (G := f) wide x y

end Career

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]

structure Elevator (s : g.Shop) : Prop where
  remote
    {I : Type} {W : I → WireSys B.N} {U : UFrame I}
    {K : Career s U W} {f m} {wide μ ν x y}
    {M : Meeting S W} {r : Mission.Run W M.o M.l (fun _ => M.a)} :
    Rise U K.f K.m f m →
    K.Resonates M wide μ x →
    (K.extend f m).Resonates (M.next r) wide ν y →
    Encore K.f U M.run r →
      K.Up f m wide x y
  actual
    {I : Type} {U : UFrame I} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
    {K : Career s U (fun _ => o.sys)} {f m} {wide μ ν x y}
    {T T' : I → Terrain l (fun _ => a)} {b : Banner l a}
    {w} {α : K.Film w} {w'} {β : (K.extend f m).Film w'} :
    Rise U K.f K.m f m →
    K.Engages T b α wide μ x →
    (K.extend f m).Engages T' b β wide ν y →
    (∀ᶠ i in U.f, Mirror K.f (T i) (T' i)) →
      K.Up f m wide x y
  speak
    {I : Type} {W : I → WireSys B.N} {U : UFrame I}
    {K : Career s U W} {f m} :
    Rise U K.f K.m f m →
    K.Runs → (K.extend f m).Runs →
    ∀ (t : Buoy I B.N.op),
    t.Valid K.lot → t.Valid (K.extend f m).lot →
    ∀ (e : climbs K.years K.m m U (t.batch K.lot))
       (x : (K.radio t).Cut) (y : ((K.extend f m).radio t).Cut),
      (∀ᶠ i in U.f, x i ≍ y i) →
      (climb e).hom.push ((K.radio t).speak U x) =
        ((K.extend f m).radio t).speak U y

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] in
lemma Career.extend_note (K : Career s U W) {f m}
    (h : Rise U K.f K.m f m) (r : (K.extend f m).Runs) (x y : ℕ)
    {t} (l : Sticker.Lit t K.st) :
    ∀ᶠ i in U.f, K.note x y t i = (K.extend f m).note x y t i := by
  filter_upwards [h.larger, r.sound, l.allowed.valid] with i hi n hv
  -- Same argument as Crest.Trident: lookup for the zoom is stable
  -- because tokens of a sticker are legal in the old book.
  have w (t' : Sticker I) (a : t'.bag i ⊆ t.bag i) :
      t'.word K.tray i = t'.word (K.extend f m).tray i := by
    have s : K.tray i ⊆ (K.extend f m).tray i := hi.sub
    have n : ((K.extend f m).tray i).Names := n.names
    rw [Sticker.word, Sticker.word, ← Tray.base_eq n s (a.trans hv)]
    refine Badges.withZoom_congr fun _ hb => ?_
    obtain ⟨p, hp, b⟩ := Finset.mem_biUnion.mp ((n.mono s).base_sub (a.trans hv) hb)
    simp only [Tray.badgeZoom, Tray.zoom, (Ticket.badge_spec b).1,
      n.lookup (s hp), (n.mono s).lookup hp]
  rw [note, note, Sticker.shipment, Sticker.shipment,
    w _ (Finset.filter_subset ..), w _ (Finset.filter_subset ..), w _ le_rfl]

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
