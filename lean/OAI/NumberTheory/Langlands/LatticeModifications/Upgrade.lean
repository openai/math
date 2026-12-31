module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Trident
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Deployment
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Awake
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Annual upgrade of width budgets

Upgrade a budget found by working on fresh frames, one year of stationary
parameters at a time, to an actual-tariff bound (for finite families and
possibly restricted coupon fares). Use
`trident` on the excess spend for each finite family, with all the yearly
parameters (including viewport width) regarded as year data even in bigger
rooms.

Input:
* Placards made from one rule, a `Form`, depending only on the year terrain
  and the shipment. Joint-and-two-slot shipment is stable.
* In each fresh deck we know how to deploy at constant width.
* Hall switch: In a room the spend, seen at any widths rising to infinity,
  is sticker-invariant in the limit.

No uniformity in terrain, ticket or width is required in the second item.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Supply PIT KH Stereo Filter Anchor Almanac
open scoped _root_.Topology

@[expose] section
variable {I : Type} {U : UFrame I}
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a}
variable {T : I → Terrain l (fun _ => a)} {s t : I → Shipment}

/-- Spend on a finite family of coupons, in year currency. -/
def spend (U : UFrame I) (P : Placard o b T s) (W : I → ℝ)
    {D : Type} (d : D → b.Plaint (venues T)) (n : Finset D) (i : I) :=
  rk (n.sup fun x => P.saleW W (d x) i) / (widthTariff o T s U W).fee i

/-- Hall switch criterion. -/
def Level (L : Fare → Prop) (U : UFrame I) (P : Placard o b T s) (Q : Placard o b T t) (W : I → ℝ) :=
  ∀ (Ω : Plaque S) {D : Type} (d : D → b.Plaint (venues T)),
    (∀ j, (d j).Good U Ω ∧ L (d j).q) → ∀ n : Finset D,
      Tendsto (fun i => spend U P W d n i - spend U Q W d n i) U.f (𝓝 0)

/-- Budget at varying widths for restricted fares. -/
def Paid (L : Fare → Prop) (U : UFrame I) (P : Placard o b T s) (μ : ℝ) :=
  ∀ W : I → ℝ, Tendsto W U.f atTop →
    ∀ (Ω : Plaque S) {D : Type} (d : D → b.Plaint (venues T)),
    (∀ j, (d j).Good U Ω ∧ L (d j).q) → ∀ n : Finset D, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, spend U P W d n i ≤ budget μ Ω + ε

/-- Hall switch criterion. -/
def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Multi.Level (R : Set (l.RootDay a))
    (L : Fare → Prop) (U : UFrame I) (P : Placard o b T s) (Q : Placard o b T t) (W : I → ℝ) :=
  ∀ (Ω : Plaque S) {D : Type} (d : D → b.Plaint (venues T)),
    (∀ j, Multi.Good R U Ω (d j) ∧ L (d j).q) → ∀ n : Finset D,
      Tendsto (fun i => spend U P W d n i - spend U Q W d n i) U.f (𝓝 0)

/-- Budget at varying widths for restricted fares. -/
def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Multi.Paid (R : Set (l.RootDay a))
    (L : Fare → Prop) (U : UFrame I) (P : Placard o b T s) (μ : ℝ) :=
  ∀ W : I → ℝ, Tendsto W U.f atTop →
    ∀ (Ω : Plaque S) {D : Type} (d : D → b.Plaint (venues T)),
    (∀ j, Multi.Good R U Ω (d j) ∧ L (d j).q) → ∀ n : Finset D, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, spend U P W d n i ≤ budget μ Ω + ε

def Static (R : Set (l.RootDay a)) (U : UFrame I) (P : Placard o b T s)
    (μ : ℝ) (W : I → ℝ) :=
  ∀ (Ω : Plaque S) {D : Type} (d : D → b.Plaint (venues T)) (n : Finset D),
    (∀ j ∈ n, Multi.Good R U Ω (d j)) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, spend U P W d n i ≤ budget μ Ω + ε

variable {R : Set (l.RootDay a)}
variable {L : Fare → Prop}

lemma spend_le {P : Placard o b T s} {W : I → ℝ} {μ}
    (h : P.Deploys U μ W) {Ω : Plaque S} {D : Type} {d : D → b.Plaint (venues T)}
    (n : Finset D) (g : ∀ j ∈ n, (d j).Good U Ω) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in U.f, spend U P W d n i ≤ budget μ Ω + ε := by
  classical
  have h' := h Ω (n.attach.image fun (j : ↥n) => ⟨d j,g j j.property⟩) ε e
  filter_upwards [h'] with i hi
  unfold spend
  rw [← n.attach_image_val, Finset.sup_image]
  rw [Finset.sup_image] at hi
  exact hi

lemma level_singleton {P : Placard o b T s} {Q : Placard o b T t} {W : I → ℝ} :
    Multi.Level {b.root} L U P Q W ↔ Level L U P Q W := by
  simp only [Multi.Level, Multi.good_singleton, Level]

lemma paid_singleton {P : Placard o b T s} {μ} :
    Multi.Paid {b.root} L U P μ ↔ Paid L U P μ := by
  simp only [Multi.Paid, Multi.good_singleton, Paid]

abbrev Form (o : Outpost B) {l : S.Scope o.p} (b : Banner l a) :=
  ∀ (z : Terrain l (fun _ => a)) (w : Shipment),
    Placard o b (fun _ : Unit => z) (fun _ => w)

def advert (P : Form o b) (T : I → Terrain l (fun _ => a)) (s : I → Shipment) :
    Placard o b T s where
  x i := (P (T i) (s i)).x ()
  z i := (P (T i) (s i)).z ()

abbrev manifest (x z : ℕ) (t : Tray) (A : Tokens) : Shipment :=
  ⟨letters t (A.onSlots {x}), letters t (A.onSlots {z}), letters t A⟩

/-- The advert on the sticker's shipment. -/
abbrev pitched (P : Form o b) (T : I → Terrain l (fun _ => a)) (e : Deck U)
    (k : Sticker I) :=
  advert P T (fun i => manifest b.x b.z (e.tray i) (k.bag i))

def Hall (R : Set (l.RootDay a)) (L : Fare → Prop) (P : Form o b) (q : Qty) (f : Face) (gate : ℕ)
    (T : I → Terrain l (fun _ => a)) (e : Deck U) :=
  ∀ W : I → ℝ, Tendsto W U.f atTop →
    ∀ k k' : Sticker I,
      k.fare = q → k'.fare = q →
      k.Focal (hall e f gate) → k'.Focal (hall e f gate) →
      Multi.Level R L U (pitched P T e k) (pitched P T e k') W

omit [GenericKit] in
lemma Gilt.focal {e : Deck U} {f gate q A m} (h : Gilt e f gate q A m) :
    Sticker.Focal ⟨A,m,q⟩ (hall e f gate) :=
  ⟨⟨h.toOrdMark,h.exact_for,h.strip,h.trim⟩,h.same.mono fun _ h t ht => Or.inl (h t ht)⟩

omit [GenericKit] in
lemma manifest_eq {x z : ℕ} {t t' : Tray} (n : t'.Names) (s : t ⊆ t')
    {A : Tokens} (h : A ⊆ t.kit.tokens) :
    manifest x z t A = manifest x z t' A := by
  unfold manifest
  have e (S) : A.onSlots S ⊆ t.kit.tokens := (Finset.filter_subset _ _).trans h
  rw [letters_stable s n h, letters_stable s n (e _), letters_stable s n (e _)]

private def pulled {J : Type} (π : J → I) (d : b.Plaint (venues T)) :
    b.Plaint (venues (T ∘ π)) :=
  ⟨d.port,d.q,fun j => d.c (π j)⟩

private lemma pulled_good {Ω} {J : Type} {V : UFrame J} {π : J → I}
    (p : Tendsto π V.f U.f) {d : b.Plaint (venues T)} (g : Multi.Good R U Ω d) :
    Multi.Good R V Ω (pulled π d) := by
  obtain ⟨r,m,g⟩ := Multi.good_iff.mp g
  obtain ⟨δ,pos,h⟩ := g.nears
  exact Multi.good_iff.mpr ⟨r,m,⟨g.reads,g.fits,δ,pos,p.eventually h⟩,g.inside⟩

private lemma pure_good {Ω} {d : b.Plaint (venues T)} (g : Multi.Good R U Ω d) :
    ∀ᶠ i in U.f, ∀ {J : Type} (V : UFrame J), Multi.Good R V Ω (pulled (fun _ : J => i) d) := by
  obtain ⟨r,m,g⟩ := Multi.good_iff.mp g
  obtain ⟨δ,pos,h⟩ := g.nears
  filter_upwards [h] with _ hi
  exact fun _ => Multi.good_iff.mpr ⟨r,m,⟨g.reads,g.fits,δ,pos,Eventually.of_forall fun _ => hi⟩,g.inside⟩

omit [GenericKit] in
private lemma pass {g h r : I → ℝ}
    (eqn : Tendsto (fun i => h i - g i) U.f (𝓝 0))
    (t : Tendsto (fun i => max (g i - r i) 0) U.f (𝓝 0)) :
    Tendsto (fun i => max (h i - r i) 0) U.f (𝓝 0) := by
  have m := t.add (eqn.max (tendsto_const_nhds (x := (0:ℝ))))
  rw [max_self, add_zero] at m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun _ => le_max_right _ _) ?_
  intro i
  refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  calc
    h i - r i = g i - r i + (h i - g i) := by ring
    _ ≤ _ := add_le_add (le_max_left ..) (le_max_left ..)

private lemma ren {J : Type} (V : UFrame J) (π : J → I) (P : Form o b)
    (s : J → Shipment) (W : I → ℝ) {D : Type} (d : D → b.Plaint (venues T))
    (n : Finset D) (j : J) :
    spend V (advert P (T ∘ π) s) (W ∘ π) (pulled π ∘ d) n j =
      spend U (advert P T (fun _ => s j)) W d n (π j) := rfl

/-- Annual upgrade at a focal sticker. -/
theorem upgrade {e : Deck U} {f G : Face} {gate : ℕ}
    (P : Form o b) (k : Sticker I) (u : e.Under G) (c : e.Covers f)
    (nf : f.Nonempty) (focus : k.Focal (hall e f gate))
    {y : I → ℝ} {μ} (avg : Tendsto y U.f (𝓝 μ))
    (old : Hall R L P k.fare f gate T e)
    (sw : ∀ {J : Type} {V : UFrame J} (g : Deck V), g.Under G → g.Covers f →
      ∀ π : J → I, Tendsto π V.f U.f →
        (∀ z ∈ g, Echo π e.epoch z.tempo.regime.lo) →
        Hall R L P k.fare f gate (T ∘ π) g)
    (fresh : ∀ᶠ i in U.f, ∀ {J : Type} {V : UFrame J} (g : Deck V),
      g.Under G → g.Covers f → g.card = 1 → g.Covers G →
        ∀ l : Sticker J, l.fare = k.fare → l.Focal (hall g f gate) →
          ∀ w : ℝ, 1 ≤ w →
            Static R V (pitched P (fun _ => T i) g l) (y i) (fun _ => w)) :
    Multi.Paid R L U (pitched P T e k) μ := by
  intro W hw Ω D d gd n ε pos
  let r (i) := budget (y i) Ω
  let f₀ (i) (t : Tray) (A : Tokens) :=
    spend U (advert P T (fun _ => manifest b.x b.z t A)) W d n i
  let β (i) (t) (A) := max (f₀ i t A - r i) 0
  have st : Stable β := by
    intro i t t' s z A h
    dsimp only [β, f₀]
    rw [manifest_eq z s h]
  suffices ∃ A m, Gilt e f gate k.fare A m ∧
      Tendsto (fun i => β i (e.tray i) (A i)) U.f (𝓝 0) by
    obtain ⟨A,m,gilt,h⟩ := this
    have same := old W hw k ⟨A,m,k.fare⟩ rfl rfl focus gilt.focal Ω d gd n
    have h₁ := pass (r := r) same (h.congr fun i =>
      congrArg (fun z => max (z - r i) 0) <|
        (ren (U := U) U id P (fun j => manifest b.x b.z (e.tray j) (A j)) W d n i).symm)
    have h₂ := h₁.add (avg.mul_const (area Ω))
    rw [zero_add] at h₂
    filter_upwards [h₂.eventually (ge_mem_nhds (lt_add_of_pos_right _ pos))] with i hi
    show spend U (pitched P T e k) W d n i ≤ _
    exact (sub_le_iff_le_add.mp (le_max_left _ (0:ℝ))).trans hi
  refine trident u c nf focus.white gate st ?_ ?_
  · -- Fresh rooms: widths and years are frozen. The plaint
    -- reindexes well at almost every year.
    filter_upwards [hw.eventually (eventually_ge_atTop 1), fresh,
        (eventually_all_finset n).mpr fun j _ => pure_good (gd j).1]
      with i wi fr ok
    intro J V a u c one full A m g
    have p := fr a u c one full ⟨A,m,k.fare⟩ rfl g.focal (W i) wi
    refine tendsto_order.2 ⟨fun _ hn => .of_forall fun _ =>
      hn.trans_le (le_max_right _ _), fun z hz => ?_⟩
    filter_upwards [p Ω _ n (fun j hj => ok j hj V) _ (half_pos hz)] with j hj
    refine max_lt ?_ hz
    have : f₀ i (a.tray j) (A j) ≤ r i + z/2 :=
      Eq.trans_le (ren (U := U) V (fun _ => i) P (fun k => manifest b.x b.z (a.tray k) (A k))
        W d n j).symm hj
    exact sub_lt_iff_lt_add.mpr (this.trans_lt (by linarith only [hz]))
  · -- Hall echo rooms
    intro J V a u c π p echo A m B m' g h
    have same := sw a u c π p echo (W ∘ π) (hw.comp p)
      ⟨B,m',k.fare⟩ ⟨A,m,k.fare⟩ rfl rfl h.focal g.focal Ω _ (fun j => ⟨pulled_good p (gd j).1,(gd j).2⟩) n
    intro hh
    exact pass (g := fun j => f₀ (π j) (a.tray j) (A j))
      (h := fun j => f₀ (π j) (a.tray j) (B j)) (r := r ∘ π)
      (same.congr fun j => congrArg₂ (· - ·)
        (ren (U := U) V π P (fun k => manifest b.x b.z (a.tray k) (B k)) W d n j)
        (ren (U := U) V π P (fun k => manifest b.x b.z (a.tray k) (A k)) W d n j)) hh

section SameYears

variable (P : Form o b)

lemma spend_congr_at {i} (eqn : s i = t i) (W : I → ℝ)
    {D : Type} (d : D → b.Plaint (venues T)) (n : Finset D) :
    spend U (advert P T s) W d n i = spend U (advert P T t) W d n i := by
  have hs := ren (U := U) U id P s W d n i
  rw [eqn] at hs
  exact hs.trans (ren U id P t W d n i).symm

lemma deploys_congr {W : I → ℝ} {μ} (eqn : s =ᶠ[U.f] t)
    (h : (advert P T s).Deploys U μ W) :
    (advert P T t).Deploys U μ W := by
  intro Ω n ε e
  filter_upwards [eqn,h Ω n ε e] with i q h₁
  exact (spend_congr_at (U := U) P q W Subtype.val n).symm.le.trans h₁

lemma invests_congr [U.CI] {μ} (eqn : s =ᶠ[U.f] t)
    (h : (advert P T s).Invests U μ) :
    (advert P T t).Invests U μ :=
  Placard.invests_iff.mpr fun _ hw =>
    deploys_congr P eqn (Placard.invests_iff.mp h _ hw)

lemma static_congr {μ} {W : I → ℝ} (eqn : s =ᶠ[U.f] t)
    (h : Static R U (advert P T s) μ W) :
    Static R U (advert P T t) μ W := by
  intro Ω D d n g ε e
  filter_upwards [eqn, h Ω d n g ε e] with i eqn h'
  exact (spend_congr_at P eqn W d n).symm.le.trans h'

lemma paid_congr {μ} (eqn : s =ᶠ[U.f] t)
    (h : Multi.Paid R L U (advert P T s) μ) :
    Multi.Paid R L U (advert P T t) μ := by
  intro W hw Ω D d gd n ε pos
  filter_upwards [eqn, h W hw Ω d gd n ε pos] with i e h'
  exact (spend_congr_at P e W d n).symm.le.trans h'

lemma level_congr {W : I → ℝ} {s' t' : I → Shipment}
    (es : s =ᶠ[U.f] s') (et : t =ᶠ[U.f] t')
    (h : Multi.Level R L U (advert P T s) (advert P T t) W) :
    Multi.Level R L U (advert P T s') (advert P T t') W :=
  fun Ω _ d g n => (h Ω d g n).congr' <| (es.and et).mono fun _ e =>
    congrArg₂ (· - ·) (spend_congr_at P e.1 W d n) (spend_congr_at P e.2 W d n)

end SameYears

omit [GenericKit] in
lemma focal_shift {R R' : PIT.Station I} {k : Sticker I}
    (h : k.Focal R) (u : R.U = R'.U) (f : R.F = R'.F)
    (eqn : R.K =ᶠ[R.U.f] R'.K) (gate : R.batch = R'.batch)
    (pad : R.pad = R'.pad) (trim : RoleSpare R.U k.bag → R'.trim k.bag) :
    k.Focal R' := by
  refine {
    white := f ▸ h.white
    width := ⟨f ▸ h.width.supports, f ▸ u ▸ h.width.current, u ▸ h.width.le,
      fun _ _ e => pad ▸ u ▸ h.width.upper _ _ e⟩
    allowed := ⟨?_, f ▸ u ▸ h.allowed.fits⟩
    marked := ?_
    gate := ?_
    trim := trim h.roleSpare
    plain := u ▸ h.plain
    forMark := f ▸ u ▸ h.forMark
    strip := u ▸ h.strip
    roleSpare := u ▸ h.roleSpare
    same := u ▸ gate ▸ h.same }
  · rw [← u]
    filter_upwards [eqn,h.allowed.valid] with i e a
    rwa [← e]
  · rw [← u, ← f]
    filter_upwards [eqn,h.marked] with i e a
    rwa [← e]
  · unfold PIT.Station.Gate
    rw [← u, ← gate, ← f]
    exact h.gate

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
