module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Admission jacket

Unpacks the conditions on a unary photograph in an enlisted album
to realize the corresponding bare year and the horizontal journeys at
its actual plate.

Admission only checks terrain, deck, records and the chosen setting (stage);
and a horizontal augment only needs additionally a jog, deck inclusion
and the ordinary record transition test.

In particular the marked unit bound for synchronization is *not* an
extra hypothesis. In proving it directly here with fixed climates we
track all plain markers, including ones with reserve tokens: we do not
assume the unit-rate test itself quantified over reserves.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

namespace Author.Album
namespace Snap.Photo

/-- Unary admission.
Choose a face in focus containing the photographed face; the latter
covered; and an active setting of this stage (geometric inputs).
-/
structure Admitted (p₀ : a.Photo) (border : Legend.Patch l) : Prop where
  focus : ∃ f, a.InFocus f ∧ p₀.g ⊆ f
  covers : a.d.Covers p₀.g
  active : p₀.stage.Active border a.t p₀.j

namespace Admitted

theorem nonempty (hp : p₀.Admitted border) : p₀.g.Nonempty :=
  (Finset.image_nonempty (f := Prod.fst)).mp (show p₀.g.slots.Nonempty from
    hp.active.slots.symm ▸ Finset.singleton_nonempty _)

theorem session (hp : p₀.Admitted border) (r : b.Range) : p₀.Session border :=
  ⟨hp.active, hp.focus.imp fun _ => And.imp_left (·.clear r)⟩

end Admitted
end Snap.Photo

namespace Enlisted

variable [LocalCore C] [SemTensor C] [TailTensor C]

variable (h : b.Enlisted border)
include h

theorem age_at (hp : p₀.Admitted border) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d p₀.g a.m :=
  let ⟨_, foc, _⟩ := hp.focus
  h.age foc hp.nonempty hp.covers

end Enlisted
end Author.Album

namespace Theme

open PIT

omit [GenericKit] in
/-- With fixed prices we can bound any plain-marker unit change on
a unary augment directly from the prices. -/
private theorem ratio_bound {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {T : Theme I} {f g : Face} {j : ℕ}
    {x y : T.Records} {r : ℝ}
    {A B : T.Patch} {d e : Deck U}
    {q : Fuel} {s t : Schedule c}
    (h : Records.Augment U f x g y r) (ne : f.Nonempty) (slots : f.slots = {j})
    (left : A.Fueled U q (fun _ => s)) (right : B.Fueled U q (fun _ => t))
    (a : A.OK d x) (b : B.OK e y)
    (sound : ∀ᶠ i in U.f, (y i).Sound) :
    Custodian.Period.UnitBound (x.station U f) (y.station U g) := by
  intro w X m p
  constructor
  · have k := h.kit sound
    refine {
      white := ⟨p.white.supports.mono h.face, p.white.nonneg,
        fun i hi => p.white.positive i (h.slots.symm ▸ (show i ∈ g.slots from hi))⟩
      width :=
        ⟨p.width.supports.mono h.face, p.width.current.mono fun _ hi => hi.mono h.face,
          p.width.le, p.width.upper⟩
      allowed := p.allowed.enlarge k h.face
      marked := ?_
      gate := p.gate.mono fun _ hi _ => hi ne
      trim := p.trim
      plain := p.plain }
    change ∀ᶠ i in U.f, (y.kit i).Marked (X i) (m i) ∧ (m i).slots = g.slots
    filter_upwards [k, p.allowed.valid, p.marked] with i k v ⟨mark,sl⟩
    exact ⟨(Kit.marked_iff k v).mp mark, sl.trans h.slots⟩
  · refine ⟨f.sup' ne (fun c => t.pixel c / s.pixel c), ?_⟩
    change ∀ᶠ i in U.f, (y.scale i).unit (m i) ≤ _ * (x.scale i).unit (m i)
    filter_upwards [left, right, a.scale, b.scale, p.allowed.valid, p.allowed.fits,
      p.marked, a.tray, b.tray, h.enlarges, sound] with i l r ax by' ok ft mark dtray etray enl snd
    have n : (e.tray i).Names := etray ▸ snd.names
    have sub : d.tray i ⊆ e.tray i := by rw [← dtray, ← etray]; exact enl.sub
    have hw : (m i).word ⊆ (d.tray i).kit.tokens := by rw [← dtray]; exact mark.1.subset.trans ok
    rw [l] at ax
    rw [r] at by'
    have hx : (x.scale i).unit (m i) = (q.regulator s (d.tray i)).unit (m i) :=
      Finset.prod_congr rfl fun _ ht => ax _ (hw ht)
    have hy : (y.scale i).unit (m i) = (q.regulator t (d.tray i)).unit (m i) :=
      Finset.prod_congr rfl fun _ ht => (by' _ ((Tray.kit_mono n sub).1 (hw ht))).trans
        (q.regulator_sub _ n sub (hw ht)).symm
    apply (div_le_iff₀ ((x.scale i).unit_pos _)).mp
    have sing : (m i).slots = {j} := mark.2.trans slots
    have mem : (m i).token j ∈ (m i).word := by
      rw [Marker.word, sing, Finset.image_singleton]; exact Finset.mem_singleton_self _
    have col : (j,(m i).name j) ∈ f := ft.2 _ (mark.1.subset mem) _ _ rfl
    rw [hy, hx, q.regulator_unit, q.regulator_unit, q.scale_unit, q.scale_unit,
      mul_div_mul_left _ _ ((q.proxy _).unit_pos (m i)).ne', ← Finset.prod_div_distrib,
      Marker.word, sing, Finset.image_singleton, Finset.prod_singleton]
    exact Finset.le_sup' (f := fun c => t.pixel c / s.pixel c) col

end Theme
namespace Author.Album.Enlisted

variable [LocalCore C] [SemTensor C] [TailTensor C]

theorem neighbor (h : b.Enlisted border)
    (hp : p₀.Admitted border) (hp' : p₁.Admitted border) {J : S.Jog} {r : ℝ}
    (jog : J.Runs p₀.g a.t a'.t p₀.j) (sub : a.d ⊆ a'.d)
    (rate : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r) :
    p₀.Neighbor p₁ J := by
  have s := hp.active.slots
  have slot : p₀.j = p₁.j :=
    Finset.singleton_inj.mp (s.symm.trans (rate.slots.trans hp'.active.slots))
  obtain ⟨_, l, _⟩ := hp.focus
  obtain ⟨_, r', _⟩ := hp'.focus
  exact ⟨slot, jog, rate.face, sub, rate.enlarges, Theme.ratio_bound rate hp.nonempty s
    (h.toRange.hearth h.warm l.fits).fueled
    (h.toRange.hearth h.warm r'.fits).fueled
    l.ok r'.ok (h.age_at hp').sound⟩

end Author.Album.Enlisted
end OAI.NumberTheory.Langlands.LatticeModifications
