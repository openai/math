module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Ink.InkDeliver
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.RotateId
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather

/-!
# Proof of wage service

First a generic relay argument extending measurements to all
decks on the frame. It suffices to pay across the two inclusions
through the tile deck (one invertible), then induct along walks.

Next wage issuance at arbitrary admitted photographs. Horizontal
delivery through next arrows; by specializing to the still jog
this gives the carrying property at the deck inclusion in the relay.
-/

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission

open _root_.CategoryTheory DG Supply Travel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {S : Theme I}
    {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
    {D : Depot K}
    {g f : Face}

namespace Depot

/-- A relation between measurements on decks, over fixed year/face data. -/
abbrev DeckRel (D : Depot K) (U : UFrame I) (x : Years K S) (g : Face) :=
  Deck U → (m : S.Records) → Deck U → (n : S.Records) →
    ((D.Venue U x g m).C ⟶ (D.Venue U x g n).C) → Prop

namespace DeckRel

structure Relays (R : D.DeckRel U x g) (P : Deck U → S.Records → Prop) : Prop where
  refl {d m} : P d m → R d m d m (𝟙 _)
  comp {d m e n v t a b} : P v t → R d m e n a → R e n v t b → R d m v t (a ≫ b)
  sym {d m e n a} : P e n → R d m e n a → ∀ [IsIso a], R e n d m (inv a)
  mono {d m e n} : P d m → P e n → d ⊆ e →
    Theme.Records.Augment U g m g n 1 → R d m e n (D.incl U x g m n)

variable {R : D.DeckRel U x g} {P : Deck U → S.Records → Prop}
    [Theme.GrowLaw]

lemma Relays.walk (h : Relays R P) {β : TempoBand U} {A : S.Patch}
    (l : D.BasicLaw) (gnd : x.Ground β p s A g f)
    (w : ∀ ⦃d a m⦄, (((A.sector U g f).zone β).Station d a m) → P d m)
    {i j : S.Pad U} (hi : A.Fits β g f i) (hj : A.Fits β g f j)
    (e : i.tempo ≤ j.tempo) :
    R {i.card} i.data {j.card} j.data (D.walk x A g f i j) := by
  have tracks := gnd.tracks l
  refine (Tram.Road.rec
    (motive := fun i j a _ =>
      P {i.card} i.data ∧ P {j.card} j.data ∧
      R {i.card} i.data {j.card} j.data a)
    (edge := ?_)
    (refl := fun hi => ⟨w hi,w hi,h.refl (w hi)⟩)
    (symm := fun _ _ t => ⟨t.2.1,t.1,h.sym t.2.1 t.2.2⟩)
    (trans := fun _ _ t u => ⟨t.1,u.2.1, h.comp u.2.1 t.2.2 u.2.2⟩)
    (tracks.road hi hj e)).2.2
  intro i j m u
  refine ⟨w u.src,w u.tgt,?_⟩
  have step := gnd.step l u
  have := step.iso
  rw [← tracks.edge u, (IsIso.eq_comp_inv _).mpr step.eq]
  exact h.comp (w u.tgt)
    (h.mono (w u.src) (w u.station) (by simp) step.left.aug)
    (h.sym (w u.station) (h.mono (w u.tgt) (w u.station) (by simp) step.right.aug))

end DeckRel
end Depot
end Emission

namespace Lander.Plate

open Rush Emission Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {s : Script}
  {E : Costumer K} {P : Plate l E s} {q : Fuel}

lemma Warm.evergreen (w : P.Warm q) (v : tempo.Valid) :
    P.film.Evergreen where
  pad ng le hf fit := by
    have ok := (w.site (ng.mono le) v (fit.mono hf) le_rfl).pad le
    exact Theme.Patch.fits ⟨le,hf⟩ v ok.works

lemma Warm.relay [Serre.Available.{0}] [Theme.GrowLaw]
    (w : P.Warm q) {W : ℝ} {t : Terrain l y} {g f : Face} {D : Depot K}
    (law : D.BasicLaw) {δ : TempoBand frame}
    (hw : 1 ≤ W) (ng : g.Nonempty) (le : g ⊆ f) (fit : t.Fits f)
    {R : D.DeckRel frame (P.film.years fun _ => W) g}
    (r : R.Relays (P.film.Spots t g))
    {i j : (s.theme Index).Pad frame}
    (hi : (P.film.patch fun _ => t).Fits δ g f i)
    (hj : (P.film.patch fun _ => t).Fits δ g f j)
    (e : i.tempo ≤ j.tempo) :
    R {i.card} i.data {j.card} j.data
      (D.walk (P.film.years fun _ => W) (P.film.patch fun _ => t) g f i j) :=
  r.walk law
    ⟨w.sunrise (ng.mono le) (fair (fit.const _)) (.of_forall fun _ => hw),ng,le⟩
    (fun _ _ _ st => Film.spots_station ng fit st)
    hi hj e

end Lander.Plate
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open _root_.CategoryTheory Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG

open Author Rush Supply Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Author.Album

variable [Serre.Available.{0}]
variable {border : Legend.Patch l} {b : Album x U}

variable [LocalCore C] [SemTensor C] [TailTensor C]
    [BookLaw] [SealLaw] [DayLaw] [PrintLaw]

/-- The mailbox activation step at arbitrary width-qualified CI albums. -/
theorem Enlisted.registers (e : b.Enlisted border) (ci : U.CI) :
    b.Registers border := by
  have ink := PrintLaw.ink e.folio
  have issue {a : b.Snap} {p₀ : a.Photo} (h : p₀.Admitted border) :
      p₀.Issued border := by
    have age := e.age_at h
    have v : p₀.Visible border (fun _ => S.clock.totalDim) :=
      ⟨h.session e.toRange, ci, ⟨_,age⟩, rfl⟩
    exact ⟨ink.page v, h,v, age, age.lights⟩
  have transfer {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo} {J : S.Jog} {r}
      (h : p₀.Admitted border) (h' : p₁.Admitted border)
      (jog : J.Runs p₀.g a.t a'.t p₀.j) (sub : a.d ⊆ a'.d)
      (aug : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r) :
      p₀.Transfer p₁ J r :=
    let v := (issue h).visible
    let v' := (issue h').visible
    let m := e.neighbor h h' jog sub aug
    ⟨ink.link v v' m aug, fun _ => ink.delivers v v' m aug⟩

  refine ⟨issue,transfer,?_⟩
  intro a y t g B B' z z' j J p₀ p₁ h h' jog n
  have age := (issue h).age
  have step : Theme.Records.Augment U g a.m g a.m 1 := .self _ le_rfl rfl
  have d : (p₀.bounty n).Delivers (p₀.compare p₁ J) (g.extendTo g) (p₁.bounty n)
      (b.run.years.next U n g a.m g a.m) 1 :=
    (transfer h h' jog (show a.d ⊆ a.d from le_rfl) step).delivers n
      ((b.run.years.stage U).admits_here ..)
  have eq : b.run.years.next U n g a.m g a.m = 𝟙 _ := age.next_stationary _
  rw [Face.extendTo_self, eq] at d
  intro _ _ _ _ ac i k _ hs
  exact (((issue h').pays n).isCharge ac (k.eligible hs)).collect_id.symm.trans (d i k hs)

end Author.Album

namespace Lander.Tape.Slot

variable [Serre.Available.{0}]
variable {border : Legend.Patch l} {o : x.Slot H} {W : ℝ}

private abbrev ferries (o : x.Slot H) (h : 1 ≤ W) {y}
    (t : Terrain l y) {g : Face} {B : Forecourt l} (z : B.Stage g) (j : ℕ)
    (n : Seal.Mode) :
    (bareDepot K n).DeckRel frame (P.film.years fun _ => W) g :=
  fun d m e k u =>
    (((o.snap h t d m).capture j z).bounty n).Carries
      (((o.snap h t e k).capture j z).bounty n) u 1

private theorem relays {h : 1 ≤ W} (year : (o.booth h).Registers border)
    {y} {t : Terrain l y} {g : Face} {B : Forecourt l} {z : B.Stage g} {j : ℕ}
    (act : z.Active border t j) (n : Seal.Mode) :
    (o.ferries h t z j n).Relays (P.film.Spots t g) := by
  have ad {d m} (s : P.film.Spots t g d m) :
      ((o.snap h t d m).capture j z).Admitted border := admit_snap s act
  let st {d m} (s : P.film.Spots t g d m) := ((year.issue (ad s)).pays n).toStable
  unfold ferries
  refine ⟨fun p => (st p).refl, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ p l r
    simpa only [one_mul] using l.comp r (st p)
  · intro _ _ _ _ _ p l inst
    simpa only [inv_one] using l.inv one_ne_zero (st p)
  · intro _ _ _ _ p q sub aug
    exact year.carries (ad p) (ad q) ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩ sub aug n

variable [LocalCore C] [SemTensor C] [TailTensor C]
    [BookLaw] [SealLaw] [DayLaw] [PrintLaw] [Theme.GrowLaw]

theorem serves_mailbox (v : tempo.Valid) (ci : frame.CI)
    (basic : ∀ n, (bareDepot K n).BasicLaw) (mb : x.Mailbox H border) :
    o.Serves border := by
  have year {W : ℝ} (h : 1 ≤ W) : (o.booth h).Registers border :=
    (mb.roster (boothHours h)).registers ci
  refine ⟨mb.warm.evergreen v, year, ?_⟩
  intro W h y t g f B z j le fit act δ i k si sk step n
  have ng : g.Nonempty :=
    (Finset.image_nonempty (f := Prod.fst)).mp (show g.slots.Nonempty from
      act.slots.symm ▸ Finset.singleton_nonempty _)
  exact mb.warm.relay (basic n) h ng le fit (relays (year h) act n) si sk step

end Lander.Tape.Slot
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Author Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG

public theorem BoothAPI.build [BookLaw] [SealLaw] [DayLaw] [PrintLaw] [Theme.GrowLaw]
    (v : Rush.tempo.Valid)
    (basic : ∀ [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] (n),
      (bareDepot K n).BasicLaw) : BoothAPI where
  serve _ mb := Lander.Tape.Slot.serves_mailbox v v.ci (fun n => basic _ n) mb
  register := Album.Enlisted.registers

end OAI.NumberTheory.Langlands.LatticeModifications
