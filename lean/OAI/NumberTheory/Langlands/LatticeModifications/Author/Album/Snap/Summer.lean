module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Unary
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Develop

/-!
# Return to a finer episode

To compare photos horizontally we must compare wallets at the *same*
year. We can revisit a photo on a smaller deck. This does not change
the booklet; its accounts are exactly the ones used by the first
shooting with new terrain / location, on words of the smaller deck.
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

open CategoryTheory.Langlands

variable {b : Album x U} {a a' : b.Snap} {f f' : Face}
  {y : ℕ → S.QuakeShape} {M : Type*}

/-- Using a snap to furnish series only (terrain decoupled). -/
abbrev float (a : b.Snap) (V : UFrame I) (t : Terrain l y) (A : Badges) (site : t.poses A → M) :=
  Spark.reg a.shooting.series V (fun _ => t) (b.H.ore S) A (fun _ => site)

lemma acct (t : Terrain l y) (A) (site : t.poses A → M)
    {i} (h : (a.m i).tray = (a.shooting.back i).tray) :
    (a.shooting.series i).acct t (b.H.ore S) A site =
    (x.spark (a.m i) (b.e i)).acct t (b.H.ore S) A site :=
  Tape.wrap x _ _ h (fun _ r => r.acct t (b.H.ore S) A site =
    (x.spark (a.m i) (b.e i)).acct t (b.H.ore S) A site) rfl

lemma Clear.copies (h : a.Clear f) (h' : a'.Clear f') (memo : x.Memo)
    (grows : ∀ᶠ j in U.f, (a'.m j).Enlarges (a.m j)) (t : Terrain l y) :
    ∀ᶠ i in U.f, ∀ A ⊆ (a.d.tray i).badges, ∀ site : t.poses A → M,
      Copies (a.float (a.d.epoch.inn i) t A site) (a'.float (a.d.epoch.inn i) t A site) := by
  have hi := a.d.epoch.eventually_iff.mp
    (grows.and (h.tray.and (h.sound.and (h'.sound.and
      (h.booked.record.and h'.booked.record)))))
  filter_upwards [hi, h.booked.under.valid.sync] with i hi sy A sub site
  refine (hi.and sy).mono ?_
  rintro j ⟨⟨g, tr, r, r', h₀, h₁⟩, sy⟩
  change Same _ ((a.shooting.series j).acct t _ A site)
    ((a'.shooting.series j).acct t _ A site)
  rw [acct _ _ _ h₀, acct _ _ _ h₁]
  change (a.d.tray i).Sync (a.d.tray j) at sy
  have sub₁ : A ⊆ (a.m j).tray.badges := by rwa [← tr, ← sy.badges]
  exact Same.iff_heq.mpr (memo.acct t _ site r r' g
    (h.booked.pos.trans_le (h.booked.high j)) sub₁)

lemma Clear.ae_room (h : a.Clear f) (gr : b.run.Ground)
    (e : U.Epoch) (t : Terrain l y) (fee : M → ℝ)
    (nn : 0 ≤ fee) {r : ℝ} (bd : ∀ x, fee x ≤ r) :
    ∀ᶠ i in U.f, ∀ A site, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (a.float (e.inn i) t A site).crate.Room (c • fee) := by
  filter_upwards [e.eventually_iff.mp (h.booked.deep.eventually (eventually_ge_atTop (max 0 r)))]
    with i z A site c hc
  refine ⟨fun x => mul_nonneg hc.1 (nn x), max 0 r, ⟨le_max_left .., z.mono ?_⟩, fun x =>
    ((mul_le_of_le_one_left (nn x) hc.2).trans (bd x)).trans (le_max_right ..)⟩
  intro j hi
  change 1 * max 0 r ≤ (b.run.locker j).c.W
  rwa [one_mul, gr.high]

variable {border : Legend.Patch l}

variable [LocalCore C] [SemTensor C] [TailTensor C] {dimmer : Finset ℕ → ℝ → ℝ}
  {fit : l.Quake → Prop} (bk : Backer b border dimmer fit)
include bk

lemma Clear.episodes (h : a.Clear f) {d : Deck U} (sub : d ⊆ a.d) (ne : d.Nonempty) :
    ∀ᶠ i in U.f, (a.shooting.redeck d).Episode b.H border dimmer f i a.t :=
  (bk.licenses.earns (h.booked.slate sub ne (.of_forall fun _ => season h.fits _))).episodes.mono
    fun _ k => k _ ⟨h.fits.legal.climate (.of_forall fun _ => rfl), h.fits⟩

namespace Photo

abbrev vol (p₀ : a.Photo) (V : UFrame I) := p₀.period.booklet.wallet V

variable {p₀ : a.Photo}
omit bk [LocalCore C] [SemTensor C] [TailTensor C] in
lemma vol_eq (p₀ : a.Photo) (V) (A) : p₀.vol V A = a.float V a.t A p₀.legend.loc := rfl

lemma Session.promises (h : p₀.Session border) {d : Deck U} (sub : d ⊆ a.d)
    (ne : d.Nonempty) :
    ∀ᶠ i in U.f, ∀ A, payOK p₀.g (d.tray i) A →
      (p₀.vol (d.epoch.inn i) A).Promising p₀.legend.O (holders a.holder)
        (p₀.period.pigment A) :=
  (h.clear.choose_spec.1.episodes bk sub ne).mono fun _ k _ ok =>
    (k.palette h.nonempty h.slots.symm h.magic).promising ok

lemma Session.room (h : p₀.Session border) (e : U.Epoch)
    {fee} (v : p₀.legend.O.Valid fee) :
    ∀ᶠ i in U.f, ∀ A, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (p₀.vol (e.inn i) A).crate.Room (c • fee) := by
  have z := h.bank bk
  obtain ⟨_, _, bd⟩ := z.sound.bounded v.mem
  exact (h.clear.choose_spec.1.ae_room (h.ground bk) e a.t fee (v.nonneg z.debit) bd).mono
    fun _ r A => by rw [vol_eq]; exact r A p₀.legend.loc

end Photo
end Album.Snap
end OAI.NumberTheory.Langlands.LatticeModifications.Author
