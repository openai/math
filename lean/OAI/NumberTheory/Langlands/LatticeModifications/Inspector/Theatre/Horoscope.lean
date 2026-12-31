module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Echo

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vernal
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.KH.WaxEra

/-!
# Through point jobs and saturated rank

Generation on Era tickets, up to negligible gaps.

In particular `Almanac.read`: with the `Almanac` credentials,
given upstream banners reaching the local ribbons asymptotically
and issuing local point stamps (criterion `Distant`), and with
a literal upstream plan (`Spelling`),
we get `Flight`: on the tested tier-5 sigil word regimes,
saturation upstream via these stamps, even clipping each early
by this plan. This is before visiting and specializing as
a whole, to match any vacancy sequence exhausting that
specialization (`catches`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}
  {T : Theatre h U y}
  {G : Legend.Patch l}

namespace Theatre

open CategoryTheory.Langlands

variable {x : Qty} {A : I → Tokens} {n : I → Marker}

theorem SetUp.marks (δ : T.SetUp) :
    OrdMark T.sta x A n ↔ Tier T.d T.f 5 x A n := by
  refine ⟨δ.stay.tier, fun u => ?_⟩
  have kit : ∀ᶠ i in U.f, T.sta.K i = T.d.kit i := δ.stay.kit
  refine ⟨⟨u.white,by cases u.width; exact ⟨‹_›,‹_›,‹_›,‹_›⟩,
    ⟨?_,u.allowed.fits⟩,?_,u.gate,u.trim⟩,u.plain⟩
  · filter_upwards [kit,u.allowed.valid] with i e k; rw [e]; exact k
  · filter_upwards [kit,u.marked] with i e k; rw [e]; exact k

theorem SetUp.supplies (δ : T.SetUp) (hx : T.f.White x) :
    ∃ A n, Tier T.d T.f 5 x A n ∧ ∀ᶠ i in U.f, (A i).width = x := by
  have decks : T.r.decks T.d T.f := ⟨δ.stay.valid, δ.under.nonempty, δ.covers, δ.stay.tray⟩
  obtain ⟨A,n,a,e,_⟩ := (Theme.Records.adjusted decks).sample_fixed Usage.empty hx
  exact ⟨_,_,δ.marks.mp a,e.2⟩

theorem SetUp.legible (δ : T.SetUp) {k} (u : Tier T.d T.f k x A n) :
    ∀ᶠ i in U.f, (glyph T.d A i).Nonempty ∧ glyph T.d A i ⊆ (T.d.tray i).sigils := by
  filter_upwards [u.allowed.valid, δ.stay.valid_letters u.load u.white] with i val ne
  exact ⟨ne,Badges.withZoom_mono ((δ.stay.valid.tray_names i).base_sub val)⟩

variable {ω : WireSys B.N} {e : ω.Emb m.outpost.sys}
  {base : I → ∀ w, B.Cuts S ω w}

/-- A literal synchronization of actual bare plans through this Wire. -/
def Literal (T : Theatre h U y) (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w) : Prop :=
  ∀ᶠ i in U.f, ∀ w ⊆ (T.d.tray i).sigils, (T.r i).plan w = e.app (base i w)

omit [QLinear B.N] in
lemma Literal.here (T : Theatre h U y) :
    T.Literal (WireSys.Emb.id _) (fun i w => (T.r i).plan w) :=
  .of_forall fun _ _ _ => rfl

variable {z : ℚ}

def ExactWord (T : Theatre h U y) (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w) (w : I → Sigils) : Prop :=
  ∀ᶠ i in U.f, (T.r i).plan (w i) = e.app (base i (w i))

/-- Literal agreement needed only on these markers. -/
def Spelling (T : Theatre h U y) (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w) (x : Qty) : Prop :=
  ∀ {A n}, Tier T.d T.f 5 x A n → T.ExactWord e base (glyph T.d A)

lemma Literal.word (lit : T.Literal e base) (δ : T.SetUp)
    {k} (u : Tier T.d T.f k x A n) : T.ExactWord e base (glyph T.d A) := by
  filter_upwards [lit,δ.legible u] with i eq leg
  exact eq _ leg.2

/-- Through such synchronization the portrait really names
subequations of the bare (in rank). At exactly these sigils,
Tier 5, common to all these visits. -/
theorem Seasoned.zodiac_word (s : T.Seasoned G)
    (lit : T.ExactWord e base (glyph T.d A))
    {o : B.Opals S ω}
    (valid : Shown h U T.f T.r x (fun _ => o.visit e) z)
    (u : Tier T.d T.f 5 x A n) :
    Tendsto (fun i =>
      gap (o z (glyph T.d A i)) (base i (glyph T.d A i)) /
        T.t.unit B.gears (glyph T.d A i)) U.f (𝓝 0) := by
  have mark := s.setup.marks.mpr u
  refine (valid.2 mark).congr' ?_
  filter_upwards [(s.badges mark).2, lit] with i exact eq
  dsimp only
  rw [exact.1, eq, Backdrop.Opals.visit, e.gap_app, exact.2]
  rw [mul_comm ((B.fuel S).ribbon _), mul_div_mul_right _ _ ((B.fuel S).ribbon_pos _).ne']

theorem Seasoned.zodiac (s : T.Seasoned G)
    (lit : T.Literal e base)
    {o : B.Opals S ω}
    (valid : Shown h U T.f T.r x (fun _ => o.visit e) z)
    (u : Tier T.d T.f 5 x A n) :
    Tendsto (fun i =>
      gap (o z (glyph T.d A i)) (base i (glyph T.d A i)) /
        T.t.unit B.gears (glyph T.d A i)) U.f (𝓝 0) := by
  exact s.zodiac_word (lit.word s.setup u) valid u

variable [Serre.Available.{0}]
  {g : Rise l Unit} {a : District g} {r : Ribbon m.outpost S}
  {q : ℚ}


section
variable (δ : T.SetUp)
include δ

omit [Serre.Available] in
private lemma stationaryMood {k} (u : Tier T.d T.f k x A n) :
    ∀ᶠ i in U.f, δ.stay.Mood x A i T.t := by
  have fits : Terrain.Fits T.f T.t := δ.final.mono δ.sub
  filter_upwards [δ.stay.moods u.load u.white] with i μ
  refine μ _ fits ?_
  obtain ⟨t',y,c⟩ := fits.singleton.limit
    (U := T.d.epoch.inn i) (T := T.venue) (.of_forall fun _ => Set.mem_singleton _)
  rwa [Set.mem_singleton_iff.mp y] at c


omit [Serre.Available] in
/-- Point-job ticket even on the earnings zooms/badges of any
exposure of this very ERA appointment. -/
lemma SetUp.logged (qn : 0 ≤ q)
    (live : XP.Live T.f q x z) {k}
    (u : Tier T.d T.f k x A n)
    (exp : T.Exposure) :
    ∀ᶠ i in U.f,
      Filigree.Ticket (exp.shot.year i) T.f q z (glyph T.d A) (A i).pay exp.shot.z := by
  have eq : exp.shot.z = δ.stay.zoom :=
    funext fun i => congrArg (fun t => t.badgeZoom) (exp.booked.back i)
  rw [eq]
  filter_upwards [stationaryMood δ u] with i mood
  have r := mood.toReceipt
  exact ⟨r.paid,r.on,r.mild,r.live qn live⟩


private lemma stationed
    (ok : GarnishAt T.d T.t T.f T.j a q z (glyph T.d A) r)
    (qn : 0 ≤ q)
    (live : XP.Live T.f q x z) {k}
    (u : Tier T.d T.f k x A n)
    {s : Sprig g} (well : Well (o := m.outpost) a s) :
    ∀ᶠ i in U.f, δ.stay.Shift (s.fleck T.venue T.j) x z A i T.t := by
  filter_upwards [ok.wages _ well, stationaryMood δ u] with i wage mood
  have receipt := mood.toReceipt
  have emp := wage _ _ ⟨receipt.paid,receipt.on,receipt.mild,receipt.live qn live⟩
  let u := stayDose (o := m.outpost) T.d T.t i (A i).pay δ.stay.zoom
  have : u.U.CI := emp.ci
  obtain ⟨_,first⟩ := emp.first
  obtain ⟨_,p,settles⟩ := emp.settles
  exact ⟨mood,mood.slots.symm.trans emp.slots,first.cased emp.native,settles.redeemable p⟩


/-- Any stamp achieving at a year continues to do so after
clipping by the actual bare plan. Even Tier 3 in a point credential. -/
lemma plan_clip
    (ok : GarnishAt T.d T.t T.f T.j a q z (glyph T.d A) r)
    (qn : 0 ≤ q)
    (live : XP.Live T.f q x z) {k}
    (u : Tier T.d T.f k x A n)
    {s : Sprig g} (well : Well (o := m.outpost) a s)
    (p : I → ∀ w, m.outpost.Cuts S w)
    (wax : WaxYears T.d T.venue (s.fleck T.venue T.j) z (fun i => p i (glyph T.d A i))) :
    WaxYears T.d T.venue (s.fleck T.venue T.j) z
      (fun i => p i (glyph T.d A i) ⊓ (T.r i).plan (glyph T.d A i)) := by
  filter_upwards [stationed δ ok qn live u well, wax] with i h wi
  exact (h.wax_iff (fun i w => p i w ⊓ (T.r i).plan w)).mpr
    (h.takes.redeems_inf ((h.wax_iff p).mp wi) h.strong)


lemma clip_wax_word (lit : T.ExactWord e base (glyph T.d A))
    (ok : GarnishAt T.d T.t T.f T.j a q z (glyph T.d A) r)
    (qn : 0 ≤ q)
    (live : XP.Live T.f q x z) {k}
    (u : Tier T.d T.f k x A n)
    {s : Sprig g} (well : Well (o := m.outpost) a s)
    (p : ∀ w, B.Cuts S ω w)
    (wax : WaxYears (o := m.outpost) (w := glyph T.d A) T.d T.venue (s.fleck T.venue T.j) z (fun i => e.app (p (glyph T.d A i)))) :
    WaxYears (o := m.outpost) (w := glyph T.d A) T.d T.venue (s.fleck T.venue T.j) z
      (fun i => e.app (p (glyph T.d A i) ⊓ base i (glyph T.d A i))) := by
  have v := plan_clip δ ok qn live u well (fun _ w => e.app (p w)) wax
  filter_upwards [v,T.d.epoch.eventually_iff.mp lit] with i vi eq
  intro N
  filter_upwards [vi N,eq] with j pass eq
  rw [e.app_inf, ←eq]
  exact pass

lemma clip_wax (lit : T.Literal e base)
    (ok : GarnishAt T.d T.t T.f T.j a q z (glyph T.d A) r)
    (qn : 0 ≤ q)
    (live : XP.Live T.f q x z) {k}
    (u : Tier T.d T.f k x A n)
    {s : Sprig g} (well : Well (o := m.outpost) a s)
    (p : ∀ w, B.Cuts S ω w)
    (wax : WaxYears (o := m.outpost) (w := glyph T.d A) T.d T.venue (s.fleck T.venue T.j) z (fun i => e.app (p (glyph T.d A i)))) :
    WaxYears (o := m.outpost) (w := glyph T.d A) T.d T.venue (s.fleck T.venue T.j) z
      (fun i => e.app (p (glyph T.d A i) ⊓ base i (glyph T.d A i))) := by
  exact clip_wax_word δ (lit.word δ u) ok qn live u well p wax

end

variable {ι : Type} [Fintype ι]

structure Almanac
    (T : Theatre h U y)
    (G : Legend.Patch l)
    (a : ι → District g)
    (q : ι → ℚ)
    (r : ι → Ribbon m.outpost S)
    (x : Qty) (z : ℚ) : Prop
    extends T.Seasoned G where
  receipts i : Garnish T.d T.t T.f T.j (a i) (q i) (r i)
  shown : Shown h U T.f T.r x (fun _ => Finset.univ.sup r) z
  live i : XP.Live T.f (q i) x z
  rates i : 0 ≤ q i
  pos : 0 < z

abbrev clippings (v : ι → Banner B S ω) (z : ℚ)
    (base : I → ∀ w, B.Cuts S ω w)
    (L : Lists v) (i : I) (w) :=
  Finset.univ.sup fun j => (L j).sup fun k =>
    (v j).stamp k z w ⊓ base i w

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] [QLinear B.N] in
lemma clippings_le (v : ι → Banner B S ω) (L : Lists v) (i w) :
    clippings v z base L i w ≤ base i w :=
  Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => inf_le_right

def Job
    (T : Theatre h U y)
    (a : District g)
    (s : Sprig g)
    (e : ω.Emb m.outpost.sys)
    (z : ℚ) (w : I → Sigils) (k : ∀ i, B.Cuts S ω (w i)) : Prop :=
  Well (o := m.outpost) a s ∧
    WaxYears (o := m.outpost) T.d T.venue (s.fleck T.venue T.j) z (w := w)
      (fun i => e.app (k i))


abbrev Below
    (T : Theatre h U y)
    (w : I → Sigils)
    (a b : ∀ i, B.Cuts S ω (w i)) :=
  Tendsto (fun i => gap (a i) (b i) / T.t.unit B.gears (w i)) U.f (𝓝 0)

/-- An authentication record, at a word regime.
The horizontal ink saturates any point earnings, and is itself
generated by the finite point earnings prescribed by *these*
portraits (plain or clipped individually to literal ordinary).
On the Wire; no width. -/
structure Saturates
    (T : Theatre h U y)
    (a : ι → District g)
    (z : ℚ)
    (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w)
    (v : ι → Banner B S ω)
    (s : ∀ j, (v j).M → Sprig g)
    (w : I → Sigils) : Prop where
  zodiac : T.Below w (fun i => raise v z (w i)) (fun i => base i (w i))
  plain j k : T.Job (a j) (s j k) e z w (fun i => (v j).stamp k z (w i))
  clipped j k : T.Job (a j) (s j k) e z w (fun i => (v j).stamp k z (w i) ⊓ base i (w i))
  upper j {c k} : T.Job (a j) c e z w k → T.Below w k (fun i => raise v z (w i))
  dense (ε : ℝ) : 0 < ε → ∀ᶠ L in atTop, ∀ᶠ i in U.f,
    rdist (raise v z (w i)) (ink v L z (w i)) ≤ ε * T.t.unit B.gears (w i)

variable {v : ι → Banner B S ω}


/-- On all ordinary marks, joint saturation and through to
the year aperture (any fixed width at which vacancy matures). -/
structure Transit
    (T : Theatre h U y)
    (a : ι → District g)
    (r : Ribbon m.outpost S)
    (x : Qty)
    (z : ℚ)
    (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w)
    (v : ι → Banner B S ω)
    (s : ∀ j, (v j).M → Sprig g) : Prop where
  reaches : (raise v).visit e = r
  saturates {A : I → Tokens} {n : I → Marker} : Tier T.d T.f 5 x A n → T.Saturates a z e base v s (glyph T.d A)
  catches {d} {pos : 0 < d} {le : d ≤ T.W} {h'} {A : I → Tokens} {n : I → Marker} :
    T.Matures r z x pos le h' → Tier T.d T.f 5 x A n →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ᶠ j in atTop, ∀ᶠ i in U.f,
      let word := wordAt (T.r i) (A i)
      rdist (h' j i (A i))
          (genRed _ (e.app (clippings v z base L i word))) ≤
        ε * T.t.unit B.gears word

/-- As Transit but only reaches the ribbon up to asymptotic distance. -/
structure Flight
    (T : Theatre h U y)
    (a : ι → District g)
    (r : Ribbon m.outpost S)
    (x : Qty)
    (z : ℚ)
    (e : ω.Emb m.outpost.sys)
    (base : I → ∀ w, B.Cuts S ω w)
    (v : ι → Banner B S ω)
    (s : ∀ j, (v j).M → Sprig g) : Prop where
  nears {A : I → Tokens} {n : I → Marker} : Tier T.d T.f 5 x A n →
    Tendsto (fun i => rdist ((raise v).visit e z (glyph T.d A i)) (r z (glyph T.d A i)) /
      T.t.unit B.gears (glyph T.d A i)) U.f (𝓝 0)
  saturates {A : I → Tokens} {n : I → Marker} : Tier T.d T.f 5 x A n → T.Saturates a z e base v s (glyph T.d A)
  catches {d} {pos : 0 < d} {le : d ≤ T.W} {h'} {A : I → Tokens} {n : I → Marker} :
    T.Matures r z x pos le h' → Tier T.d T.f 5 x A n →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ᶠ j in atTop, ∀ᶠ i in U.f,
      let word := wordAt (T.r i) (A i)
      rdist (h' j i (A i))
          (genRed _ (e.app (clippings v z base L i word))) ≤
        ε * T.t.unit B.gears word

variable {a : ι → District g} {q : ι → ℚ} {r : ι → Ribbon m.outpost S}
    {s₀ : ∀ j, (v j).M → Sprig g} {w : I → Sigils}


section

omit [Serre.Available] [QLinear B.N]

variable {u v' p₀ : ∀ i, B.Cuts S ω (w i)}

lemma Below.trans (a : T.Below w u v') (b : T.Below w v' p₀) : T.Below w u p₀ := by
  have h := a.add b
  simp only [←add_div,add_zero] at h
  exact squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le)
    (fun i => div_le_div_of_nonneg_right (gap_triangle ..) (Terrain.unit_pos ..).le)
    h

lemma Below.inf (a : T.Below w u v') :
    T.Below w u (fun i => u i ⊓ v' i) := by
  refine a.congr (fun i => ?_)
  simp only [gap, ←inf_assoc,inf_idem]

lemma Below.eventually (a : T.Below w u v') {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U.f, gap (u i) (v' i) ≤ ε * T.t.unit B.gears (w i) :=
  (a.eventually_le_const pos).mono fun _ h => (div_le_iff₀ (Terrain.unit_pos ..)).mp h

lemma below_of {u v' : ∀ i, B.Cuts S ω (w i)}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
      gap (u i) (v' i) ≤ ε * T.t.unit B.gears (w i)) : T.Below w u v' :=
  tendsto_order.2
    ⟨fun _ n => .of_forall fun _ =>
        n.trans_le (div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le),
      fun _ p => (h _ (half_pos p)).mono fun _ a =>
        ((div_le_iff₀ (Terrain.unit_pos ..)).mpr a).trans_lt (half_lt_self p)⟩


variable {β : Type}

lemma below_sup {u v' : β → ∀ i, B.Cuts S ω (w i)}
    (L : Finset β) (h : ∀ j, T.Below w (u j) (v' j)) :
    T.Below w (fun i => L.sup fun j => u j i) (fun i => L.sup fun j => v' j i) :=
  tending_sup L (fun _ => Terrain.unit_pos ..) h

lemma sup_below {u : β → ∀ i, B.Cuts S ω (w i)}
    (L : Finset β) (h : ∀ j, T.Below w (u j) v') :
    T.Below w (fun i => L.sup fun j => u j i) v' :=
  tended_by L (fun _ => Terrain.unit_pos ..) h


lemma below_map_iff (g : ω.Emb m.outpost.sys) :
    T.Below w (fun i => g.app (u i)) (fun i => g.app (v' i)) ↔ T.Below w u v' := by
  simp only [Below,g.gap_app]

lemma both_iff :
    Tendsto (fun i => rdist (u i) (v' i) / T.t.unit B.gears (w i)) U.f (𝓝 0) ↔
      T.Below w u v' ∧ T.Below w v' u := by
  simp only [rdist,add_div]
  constructor
  · intro q
    have nn (a b : ∀ i, B.Cuts S ω (w i)) (i) :
        0 ≤ gap (a i) (b i) / T.t.unit B.gears (w i) :=
      div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le
    exact ⟨squeeze_zero (nn u v') (fun i => le_add_of_nonneg_right (nn v' u i)) q,
      squeeze_zero (nn v' u) (fun i => le_add_of_nonneg_left (nn u v' i)) q⟩
  · rintro ⟨a,b⟩
    exact (zero_add (0:ℝ)) ▸ a.add b

lemma below_of_le (le : u ≤ v') : T.Below w u v' :=
  below_of fun _ p => .of_forall fun i =>
    (gap_nonpos.mpr (le i)).trans (mul_nonneg p.le (Terrain.unit_pos ..).le)

end

namespace Saturates

variable (sat : T.Saturates a z e base v s₀ w)
include sat

omit [QLinear B.N] [Serre.Available]
theorem ink_near (L : Lists v) :
    T.Below w (fun i => ink v L z (w i)) (fun i => clippings v z base L i (w i)) := by
  simp only [ink, Finset.sup_apply, clippings, Banner.ink]
  exact below_sup _ fun j => below_sup _ fun k =>
    Below.inf (((sat.upper j (sat.plain j k))).trans sat.zodiac)


/-- Thus the clipping loss is also negligible **piecewise**, and
the clipped joints are just as good. -/
theorem clipped_dense (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ i in U.f,
      rdist (raise v z (w i)) (clippings v z base L i (w i)) ≤
        ε * T.t.unit B.gears (w i) := by
  filter_upwards [sat.dense _ (half_pos pos)] with L near
  filter_upwards [near,(sat.ink_near L).eventually (half_pos pos)] with i approx loss
  refine (rdist_triangle _ (ink v L z (w i)) _).trans ?_
  have sub : clippings v z base L i (w i) ≤ ink v L z (w i) := by
    simp only [ink, Finset.sup_apply, clippings, Banner.ink]
    exact Finset.sup_mono_fun fun _ _ => Finset.sup_mono_fun fun _ _ => inf_le_left
  have le : rdist (ink v L z (w i)) (clippings v z base L i (w i)) ≤ _ :=
    (add_le_of_nonpos_right (gap_nonpos.mpr sub)).trans loss
  exact (add_le_add approx le).trans (by rw [←add_mul,add_halves])


/-- The portrait is the least upper bound of jobs (even if allowing
only jobs clipped to fit the bare). -/
theorem least {u : ∀ i, B.Cuts S ω (w i)}
    (h : ∀ j s k, T.Job (a j) s e z w k →
      (∀ i, k i ≤ base i (w i)) → T.Below w k u) :
    T.Below w (fun i => raise v z (w i)) u := by
  classical
  apply below_of
  intro ε pos
  obtain ⟨L,t⟩ := (sat.clipped_dense _ (half_pos pos)).exists
  have near : T.Below w (fun i => clippings v z base L i (w i)) u :=
    sup_below _ fun j => sup_below _ fun k => h j _ _ (sat.clipped j k) (fun _ => inf_le_right)
  filter_upwards [t,near.eventually (half_pos pos)] with i approx loss
  refine (gap_triangle _ _ _).trans
    ((add_le_add ((gap_le_rdist ..).trans approx) loss).trans ?_)
  rw [←add_mul,add_halves]

end Saturates


namespace Almanac

variable (al : T.Almanac G a q r x z)

include al in
theorem here : ∃ (v : ι → Banner B S m.outpost.sys) (s : ∀ j, (v j).M → Sprig g),
    ∀ i, Escort T.d T.t T.f T.j (a i) (q i) (r i)
    (WireSys.Emb.id _) (v i) (s i) := by
  choose v s es using fun i => (al.receipts i).escort
  exact ⟨v,s,es⟩

section Flight
variable (esc : ∀ i, Distant T.d T.t T.f T.j (a i) (q i) (r i) e (v i) (s₀ i))
include al esc

private lemma nears (u : Tier T.d T.f 5 x A n) :
    Tendsto (fun i => rdist ((raise v).visit e z (glyph T.d A i))
      ((Finset.univ.sup r) z (glyph T.d A i)) /
      T.t.unit B.gears (glyph T.d A i)) U.f (𝓝 0) := by
  simp only [raise,visit_sup,Finset.sup_apply]
  have near := fun j => both_iff.mp ((esc j).reach (al.live j) al.pos (u.drop (by decide)))
  exact both_iff.mpr ⟨below_sup _ (fun j => (near j).1),
    below_sup _ (fun j => (near j).2)⟩

private lemma drapes (lit : T.ExactWord e base (glyph T.d A)) (u : Tier T.d T.f 5 x A n) :
    T.Below (glyph T.d A) (fun i => raise v z (glyph T.d A i))
      (fun i => base i (glyph T.d A i)) := by
  apply (below_map_iff e).mp
  apply (both_iff.mp (al.nears esc u)).1.trans
  refine al.toSeasoned.zodiac_word (o := Finset.univ.sup r) (base := fun i w => e.app (base i w))
    (e := WireSys.Emb.id _) ?_ al.shown u
  exact lit


theorem fills_word (lit : T.ExactWord e base (glyph T.d A)) (u : Tier T.d T.f 5 x A n) :
    T.Saturates a z e base v s₀ (glyph T.d A) := by
  have tier : Tier T.d T.f 3 x A n := u.drop (by decide)
  have earns := fun j => (al.receipts j).earns tier (al.live j) al.pos
  have wax := fun j => (esc j).wax (al.live j) al.pos tier
  let w := glyph T.d A
  have le (j) {c k} (good : T.Job (a j) c e z w k) :
      T.Below w k (fun i => (v j).opal z (w i)) := by
    apply (below_map_iff e).mp
    exact Below.trans ((earns j).upper c good.1 _ good.2)
      (both_iff.mp ((esc j).reach (al.live j) al.pos tier)).2
  have plain (j k) : T.Job (a j) (s₀ j k) e z w (fun i => (v j).stamp k z (w i)) :=
    ⟨(esc j).lights k,wax j k⟩
  refine
    { zodiac := al.drapes esc lit u
      plain := plain
      clipped := fun j k => ⟨(esc j).lights k, clip_wax_word al.setup lit (earns j)
        (al.rates j) (al.live j) tier ((esc j).lights k) _ (wax j k)⟩
      upper := ?_
      dense := ?_ }
  · exact fun j _ _ good => (le j good).trans
      (below_of_le fun _ => (Finset.le_sup (f := fun j => (v j).opal) (Finset.mem_univ j)) z _)
  · have t := joint_density (fun _ => Terrain.unit_pos ..)
        (fun j k => le j (plain j k)) (fun j => (esc j).cover (al.live j) al.pos tier)

    intro ε pos
    exact (eventually_curry_iff.mp (t.eventually_le_const pos)).mono fun _ h => h.mono fun _ hi =>
      (div_le_iff₀ (Terrain.unit_pos ..)).mp hi


theorem fills (lit : T.Literal e base) (u : Tier T.d T.f 5 x A n) :
    T.Saturates a z e base v s₀ (glyph T.d A) := by
  exact al.fills_word esc (lit.word al.setup u) u

theorem read (spelling : T.Spelling e base x) :
    T.Flight a (Finset.univ.sup r) x z e base v s₀ := by
  have full {A n} (u : Tier T.d T.f 5 x A n) :=
    al.fills_word esc (spelling u) u
  refine ⟨al.nears esc, full, ?_⟩
  intro d pos le v' A n mat tier ε ep
  have dp : (0 : ℝ) < Cloud.normalize d := (Cloud.normalize d).2
  have sat := full tier
  have mark := al.setup.marks.mpr tier
  have half := half_pos (div_pos (half_pos ep) dp)
  filter_upwards [sat.clipped_dense _ half] with L hL
  filter_upwards [mat.physical al.toSeasoned mark (half_pos ep)] with j near
  filter_upwards [hL,near,(al.badges mark).2,(al.nears esc tier).eventually_le_const half]
    with i small le exact reach
  refine (rdist_triangle _ _ _).trans ((add_le_add le ?_).trans
    (show _ + ε/2 * T.t.unit B.gears (wordAt (T.r i) (A i)) ≤ _ from ?_))
  · rw [← exact.1] at small reach
    refine ((genRedMono (Cloud.normalize d) _).rdist_le ..).trans ?_
    rw [genRedMono_scale,max_eq_left dp.le,
      ← le_div_iff₀' dp, mul_div_right_comm]
    rw [Backdrop.Opals.visit, rdist_comm, div_le_iff₀ (Terrain.unit_pos ..)] at reach
    apply (rdist_triangle _ _ _).trans
    refine (add_le_add reach ?_).trans
      (show _ + ε/2/Cloud.normalize d/2 * T.t.unit B.gears (wordAt (T.r i) (A i)) ≤ _ from ?_)
    · rw [rdist,e.gap_app,e.gap_app]; exact small
    · rw [←add_mul, add_halves]
  · rw [←add_mul, add_halves]

theorem fly (lit : T.Literal e base) :
    T.Flight a (Finset.univ.sup r) x z e base v s₀ := by
  exact al.read esc fun u => lit.word al.setup u

end Flight


variable (esc : ∀ i, Escort T.d T.t T.f T.j (a i) (q i) (r i) e (v i) (s₀ i))

include esc

omit [QLinear B.N] [Serre.Available] in
private theorem reaches : (raise v).visit e = Finset.univ.sup r := by
  rw [raise, visit_sup]
  exact Finset.sup_congr rfl fun i _ => (esc i).visit

include al


theorem saturates (lit : T.Literal e base) (u : Tier T.d T.f 5 x A n) :
    T.Saturates a z e base v s₀ (glyph T.d A) :=
  al.fills (fun j => (esc j).distant) lit u

theorem horoscope (lit : T.Literal e base) :
    T.Transit a (Finset.univ.sup r) x z e base v s₀ :=
  let f := al.fly (fun j => (esc j).distant) lit
  ⟨reaches esc,f.saturates,f.catches⟩

end Almanac


variable {a : District g} {q η : ℚ} {r : Ribbon m.outpost S}

theorem Spring.horoscope (sp : T.Spring G a q r)
    (pos : 0 < z) (pq : η ∈ Set.Ioo 0 q) (live : XP.Live T.f η x z)
    {v : Banner B S ω} {s : v.M → Sprig g}
    (esc : Escort T.d T.t T.f T.j a q r e v s)
    (lit : T.Literal e base) :
    T.Transit (fun _ : Unit => a) r x z e base (fun _ => v) (fun _ => s) := by
  have same : (Finset.univ.sup fun _ : Unit => r) = r := by simp
  have larger : XP.Live T.f q x z :=
    ⟨live.white,live.nonneg,live.le.trans (mul_le_mul_of_nonneg_right pq.2.le
      (Finset.sum_nonneg fun _ _ => live.white.nonneg _))⟩
  have al : T.Almanac G (fun _ : Unit => a) (fun _ => q) (fun _ => r) x z :=
    ⟨sp.toSeasoned, fun _ => sp.receipts,
      by rw [same]; exact sp.shown pq live, fun _ => larger, fun _ => sp.pos.le, pos⟩
  rw [←same]
  exact al.horoscope (fun _ => esc) lit

end Theatre

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
