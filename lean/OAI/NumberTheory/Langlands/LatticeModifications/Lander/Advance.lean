module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# Shipping episodes by booklet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands

open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {D : Vox R p C} {x : Tape P D}

open PIT Custodian

omit [GenericKit] in
lemma billable {g : Face} {T : Tray} {A : Badges}
    (ok : payOK g T A) (hg : g.Nonempty) : A.Nonempty := by
  have : A.slots.Nonempty := ok.slots.symm ▸ hg.image _
  exact Finset.image_nonempty.mp this

omit [GenericKit] in
lemma focused (s : PIT.Station I) {x} {u} (wx : s.F.White x)
    (h : s.here x ≤ u) (j : ℕ) (hj : j ∈ s.F.slots) :
    0 < s.F.focus j u := by
  have le (i : s.F) : (x i : ℝ) ≤ u i := h i
  obtain ⟨k,hk⟩ := wx.positive j hj
  have mem : (j,k) ∈ s.F := by
    by_contra hn
    exact hk.ne' (wx.supports _ hn)
  refine lt_of_le_not_ge (fun i => ?_) ?_
  · have : 0 ≤ u i := (Rat.cast_nonneg.mpr (wx.nonneg _)).trans (le i)
    simp only [Pi.zero_apply, Face.focus_apply]
    split
    · exact this
    · exact le_rfl
  · let i : s.F := ⟨_,mem⟩
    have : 0 < s.F.focus j u i := by
      rw [Face.focus_apply, ite_eq_left rfl]
      exact lt_of_lt_of_le (Rat.cast_pos.mpr hk) (le i)
    exact fun hn => this.not_ge (hn i)

omit [GenericKit] in
lemma wallet_switch {gear : I → Mirror.Gear} {b : Books gear}
    {σ : Type} {O : Pillar.Orchard σ} {L : Shelves gear} {w : Wallet U gear O.S b}
    {d : ℝ → ℝ} {z z'} {ok ok'} {lag lag'}
    (t : w.Trusted O L d z ok lag)
    (h : ∀ {A}, ok' A → ok A) (p : ∀ {A}, ok' A → z' A = z A)
    (q : ∀ {A B}, ok' A → ok' B → lag' A B → lag A B) :
    w.Trusted O L d z' ok' lag' where
  weather := t.weather
  dimmer := t.dimmer
  promising a := p a ▸ t.promising (h a)
  add a b c cat := by rw [p c, p a, p b]; exact t.add (h a) (h b) (h c) cat
  blend a b c := t.blend (h a) (h b) (h c)
  par a b c cat k := t.par (h a) (h b) (h c) cat (q b a k)
  warm a b c cat k := by rw [p a, p b]; exact t.warm (h a) (h b) (h c) cat (q b a k)

omit [GenericKit] in
lemma Run.Ground.deep {T : Theme I} {a : Run E T} (h : a.Ground)
    {m} {W} (w : ∀ i, a.d i = W) (e : Tendsto a.e U.f atTop) :
    (a.holder m).Deep U := by
  intro c
  refine (e.eventually (eventually_ge_atTop (W*c))).mono fun i hi => ?_
  show (a.pay i).width * c ≤ (a.locker i).c.W
  rwa [h.width, w, h.high]

namespace Shooting

variable {a : Shooting x U y}
  {H : Fleet R p} {Pch : Legend.Patch l}
  {dimmer : Finset ℕ → ℝ → ℝ}
  {f g : Face} {t : Terrain l y}
  {M : Type*} {b : Booklet a.h a.b M} {Z : Finset ℕ} {σ : Type}
  {G : Legend l y Z σ}

lemma Earnings.weather (h : a.Earnings H Pch dimmer f)
    (w : Terrain.Season.In f a.T a.epoch) :
    ∀ᶠ i in U.f, ∃ t, a.Episode H Pch dimmer f i t := by
  refine (h.episodes.and w).mono fun i ⟨e,u⟩ => ?_
  obtain ⟨t,fit,c⟩ := u.limit
  exact ⟨t,e t ⟨c,fit⟩⟩

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Stores.reg {A} (s : a.Stores H Z b) (e : A.slots = Z) (V : UFrame I) :
    ∃ site, b.wallet V A = Spark.reg a.series V a.T (H.ore S) A site := by
  choose site w using s A e
  exact ⟨site,congrArg Register.mk (funext w)⟩

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Stores.width {A} (s : a.Stores H Z b) (e : A.slots = Z) (i) :
    (b.page A i).stall.width = 1 := by
  obtain ⟨_,w⟩ := s A e i
  rw [w]
  rfl

lemma Episode.fiscal {i A} (h : a.Episode H Pch dimmer f i t)
    (s : a.Stores H Z b) (ha : Spark.Listed (a.mask i) Z A) :
    (b.wallet (a.year i) A).Fiscal (t.sched.harvest A) := by
  obtain ⟨_,w⟩ := s.reg ha.slots (a.year i)
  rw [w]
  exact Spark.Solvent.reg_fiscal h.results.solvent ha.sub ha.ne _

lemma Earnings.imprint (h : a.Earnings H Pch dimmer f) (j : a.Booked f)
    (s : a.Stores H g.slots b) (ne : g.Nonempty) :
    b.Imprint (a.station g) a.d (a.rates H) a.W where
  pos := j.pos
  alignment := (h.weather j.winter).mono fun i ⟨_,w⟩ A ok => by
    have l := w.fiscal s ⟨ok.subset,billable ok ne,ok.slots⟩
    refine ⟨⟨_,l⟩,l.printable (.of_forall fun k _ => (w.equipped k).sal _)
      (.of_forall fun k _ => (w.equipped k).sal _),(w.rated ok.subset).mono ?_⟩
    intro k u
    obtain ⟨_,ww⟩ := s A ok.slots k
    rw [s.width ok.slots, one_mul, ww]
    exact ⟨(h.ground.width k).symm,u⟩
  deep c nn := by
    have w := a.epoch.eventually_iff.mp (j.deep.eventually (eventually_ge_atTop c))
    refine w.mono fun i hi A ok => ⟨nn, hi.mono fun k hk => ?_⟩
    show (b.page A k).stall.width * c ≤ (a.run.locker k).c.W
    rwa [s.width ok.slots, one_mul, h.ground.high]

lemma Episode.palette {i} (h : a.Episode H Pch dimmer f i t)
    (ne : g.Nonempty) (zs : Z = g.slots) (o : Pch.OpenAt G t.venue) :
    ((a.booklet H G).wallet (a.year i)).Trusted G.O (holders a.h) (dimmer Z)
      (fun A => G.paint t g (A.dyes g))
      (payOK g (a.d.tray i)) (lags (a.d.tray i)) := by
  refine wallet_switch (h.trusted G o) (fun {A} ok => ?_) (fun {A} ok => ?_) (fun _ _ k => k)
  · exact ⟨ok.subset,billable ok ne,ok.slots.trans zs.symm⟩
  · exact G.paint_width t ok.face

lemma Earnings.good (h : a.Earnings H Pch dimmer f) (j : a.Booked f)
    (print : Printing (a.station g) a.d (a.rates H) a.b)
    (r : a.Paletted Pch f g G t) {lit} :
    (a.period H g G t lit).Good := by
  obtain ⟨i,v,w,o,c⟩ := r.rigid.exists
  refine {
    sound := o.honest.sound
    debit := o.honest.no_credit
    free := o.honest.free
    sleeve := .of_forall h.ground.sleeve
    printing := print
    imprint := h.imprint j (by rw [← r.slots]; exact a.stores_booklet H G) r.nonempty
    extensive := ?_
    trusted := ⟨dimmer Z,?_⟩ }
  · intro q u wq l
    show G.O.wide (G.paint t g u)
    rw [← c]
    apply o.honest.paint (w.fits.mono r.sub).legal
    rw [r.slots]
    exact focused (a.station g) wq l
  · refine (h.episodes.and r.rigid).mono fun k ⟨e,x,wx,ox,cx⟩ => ?_
    have t' := (e x wx).palette r.nonempty r.slots ox
    rw [cx] at t'
    exact t'

lemma Earnings.wages (h : a.Earnings H Pch dimmer f) (j : a.Booked f)
    (print : ∀ g, Printing (a.station g) a.d (a.rates H) a.b) :
    a.Wages H Pch dimmer f where
  toEarnings := h
  deep := h.ground.deep (fun _ => rfl) j.deep
  printing := print
  imprint₀ ne _ s := h.imprint j s ne
  imprint₁ ne _ s := h.imprint j s ne
  good r := h.good j (print _) r

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma palette_of_fixed (fit : Terrain.Fits f t) (const : ∀ᶠ i in U.f, a.T i = t)
    (ne : g.Nonempty) (sub : g ⊆ f) (zs : Z = g.slots) (o : Pch.OpenAt G t.venue) :
    a.Paletted Pch f g G t where
  nonempty := ne
  sub := sub
  slots := zs
  rigid := (a.epoch.eventually_iff.mp const).mono fun _ hi =>
    ⟨t,⟨fit.legal.climate hi,fit⟩,o,rfl⟩

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Booked.record (j : a.Booked f) :
    ∀ᶠ i in U.f, (a.m i).tray = (a.back i).tray :=
  j.ok.tray.mono fun _ t => t.trans (j.back _).symm

abbrev redeck (a : Shooting x U y) (d : Deck U) : Shooting x U y :=
  { a with d }

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Booked.slate (j : a.Booked f) {d} (s : d ⊆ a.d) (ne : d.Nonempty)
    (w : Terrain.Season.In f a.T d.epoch) :
    (a.redeck d).Slated f where
  under := j.under.subset s ne
  checks := j.ok.checks d s ne
  tray := j.record.and (j.ok.sound j.under.valid)
  back i := by
    change (a.back i).tray.Names ∧ d.tray i ⊆ (a.back i).tray
    rw [j.back]
    exact ⟨j.under.valid.tray_names i, Deck.tray_mono s i⟩
  winter := w
  pos := j.pos
  high := j.high

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Booked.slated (j : a.Booked f) : a.Slated f :=
  j.slate (by rfl) j.under.nonempty j.winter

end Shooting
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
