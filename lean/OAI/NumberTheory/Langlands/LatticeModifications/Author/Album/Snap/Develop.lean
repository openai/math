module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.YearTill
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Economic consequences of developing a fixed-climate record
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album.Snap

variable {b : Album x U} {a : b.Snap} {f g : Face}
  {Z : Finset ℕ} {σ : Type}

namespace Clear

open CategoryTheory.Langlands

lemma tray (h : a.Clear f) : ∀ᶠ i in U.f, a.d.tray i = (a.m i).tray :=
  h.booked.record.mono fun i e => (e.trans (h.booked.back i)).symm

lemma sound (h : a.Clear f) : ∀ᶠ i in U.f, (a.m i).Sound :=
  h.booked.ok.sound h.booked.under.valid

lemma actual (h : a.Clear f) (r : P.actor.Ready) (G : Legend l a.y Z σ) :
    b.run.Actual (a.period g G) := ⟨fun _ => r, rfl, h.tray, h.sound⟩

variable [LocalCore C] [SemTensor C] [TailTensor C]

lemma bank {Pch : Legend.Patch l} {dimmer : Finset ℕ → ℝ → ℝ}
    (h : a.Clear f) (lic : x.Licenses b.H Pch dimmer) (r : P.actor.Ready)
    {G : Legend l a.y Z σ} (ne : g.Nonempty) (sub : g ⊆ f) (zs : Z = g.slots)
    (o : Pch.OpenAt G a.t.venue) : (a.period g G).Bank where
  toGood := (lic.wages h.booked).good
    (Shooting.palette_of_fixed h.fits (.of_forall fun _ => rfl) ne sub zs o)
  slots := ne.image _
  binding := by
    change ∀ᶠ i in U.f, (P.actor.chart (a.m i)).book.Valid (a.d.tray i).badges
    filter_upwards [h.tray, h.sound] with i tr sn
    rw [tr]
    exact (r.valid _ sn).signed.book

end Clear

lemma mild : Pillar.Mild (a.station g) where
  pad := le_rfl
  lax _ _ sub h := Buffered.mono h sub
  union _ _ := Buffered.union

lemma beam_acts (gr : b.run.Ground) (G : Legend l a.y Z σ) (t : ℝ) (i X) :
    (a.sun t).acts a.paid i X = ((a.period g G).scalar t i).app _ := by
  unfold sun beam
  rw [dite_eq_left gr]
  rw [show (a.period g G).scalar t i = (b.run.pay i).alpha t from ?_]
  · exact (gr.acts (fun _ => t)).choose_spec _ i X
  · change (b.run.pay i).alpha ((b.run.pay i).width * (t / b.run.d i)) = _
    rw [gr.width, mul_div_cancel₀ _ (gr.pos i).ne']

lemma Clear.revisit {a' : b.Snap} {f' g' : Face} (h : a.Clear f) (h' : a'.Clear f')
    (stock : b.run.years.Stocks U b.run.buttons)
    (e : ∀ᶠ i in U.f, (a'.m i).Enlarges (a.m i))
    (marks : Period.UnitBound (a.station g) (a'.station g')) :
    Period.Revisit (M := b.run.years.machine a.m)
      (a.station g) (a'.station g') (b.run.years.machine a'.m).R where
  season := rfl
  marks := marks
  agrees := by
    change ∀ᶠ i in U.f, _
    filter_upwards [stock, h.sound, h'.sound, e] with i s snd snd' en
    exact fun _ sub => ((s.covers _ _ snd snd' en).obj (Housed.deg sub)).symm

lemma season (fit : Terrain.Fits f a.t) (V : UFrame I) :
    Terrain.Season V f a.shooting.T :=
  ⟨.of_forall fun _ => fit, a.t, fit, fit.legal.climate (.of_forall fun _ => rfl)⟩

lemma clear (fit : Terrain.Fits f a.t) (under : a.d.Under f)
    (ok : (P.film.patch a.shooting.T).OK a.d a.m)
    (pos : 0 < b.W) (high : ∀ i, b.W ≤ b.e i) (deep : Tendsto b.e U.f atTop)
    (flap : ∀ i, (a.flap i).getD (a.m i).tray = a.d.tray i) :
    a.Clear f :=
  ⟨fit, under, ok, .of_forall fun _ => season fit _, pos, high, deep, flap⟩

end Album.Snap
end OAI.NumberTheory.Langlands.LatticeModifications.Author
