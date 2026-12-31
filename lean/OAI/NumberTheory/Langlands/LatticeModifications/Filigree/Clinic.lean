module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet

/-!
Internal bridge from fiscal claims on individual epochs to buying on
Tier trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

variable (o l) in
/-- A badge epoch's inputs. -/
structure Dose where
  I : Type
  U : UFrame I
  y : ℕ → S.QuakeShape
  T : I → Terrain l y
  t : Terrain l y
  A : Badges
  z : I → Badge → ℕ

namespace Dose
variable (w : Dose o l)

abbrev word (i) := w.A.withZoom (w.z i)

structure Healthy (f : Face) : Prop where
  fits : Terrain.Fits f w.t
  climate : Terrain.Climate w.U f w.T w.t
  on : Terrain.On w.U f w.A w.z
  mild : ∀ b ∈ w.A, b.exp < 1

abbrev Cuts := ∀ i, o.Cuts S (w.word i)
abbrev cap := Terrain.cap o w.T w.t w.z w.A
abbrev Fleck (j) := _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleck (fun i => (w.T i).venue) j

def Wax {j} (φ : w.Fleck j) (b : ℝ) (k : w.Cuts) : Prop :=
  Query.Pass w.U.f (fun i => Terrain.wax o (w.T i) φ.blot (φ.center i) b (w.word i)) k

def qty : ℝ := ∑ c ∈ w.A, (c.q : ℝ)

end Dose

/-- A single price test. -/
structure Tested {g : Rise l Unit} (a : District g) (K : Set S.clock.Color)
    (f : Face) (j : ℕ) (q b : ℚ) (w : Dose o l) : Prop extends w.Healthy f where
  host : Host g w.U w.T f j K
  tier : XP.Live f q w.A.width b
  pos : 0 < b
  qpos : 0 < q
  cap : q ≤ 4*a.rate K

namespace Dose

open CategoryTheory.Langlands

variable (w : Dose o l) {g : Rise l Unit} (a : District g)

abbrev wage (b : ℝ) (t : Terrain l w.y) := a.rent (t.sched.pigment w.A) b
abbrev unit (i) := (w.T i).unit B.gears (w.word i)

/-- Receipt at any fixed actual width, high estimate even after joining
a finite roster of earned stamps. -/
def Low (b : ℝ) {M : Type} [Fintype M] (k : M → w.Cuts) : Prop :=
  ∀ W : ℝ, 1 ≤ W → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U.f,
    rk (Finset.univ.sup fun m => genRed W (k m i)) ≤
      W * (w.wage a b (w.T i) + ε) * w.unit i

/-- Incidence at a venue, with tolerance. Includes saturation rank bound
for that year's award. -/
def High (b ε : ℝ) {P : Province l} (s : Site P) (j : ℕ) (v : w.Cuts) : Prop :=
  (∀ᶠ i in w.U.f, (w.wage a b (w.T i) - ε) * w.unit i ≤ rk (v i)) ∧
  ∀ (h : w.cap.Valid w.U) (r : Viewport w.U), (∀ i, r.width i = 1) →
    debt P j h r (b • s.e) v ≤ ENNReal.ofReal ε

/-- `v` majorizes some correct stamp. -/
def Bought {j} (φ : w.Fleck j) (b : ℝ) (v : w.Cuts) : Prop :=
  ∃ k, w.Wax φ b k ∧ ∀ᶠ i in w.U.f, k i ≤ v i

end Dose

/-- Manna for individual epochs. -/
structure Clinic (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop where
  upper {g : Rise l Unit} {a : District g} {K f j q b} {w : Dose o l} :
    a.Sound D H → Tested a K f j q b w →
    ∀ {M : Type} [Fintype M] (s : M → Sprig g) (k : M → w.Cuts),
      (∀ m, Earns a.toll (s m)) →
      (∀ m, Morning D w.U w.T f ((s m).fleck w.T j) q) →
      (∀ m, w.Wax ((s m).fleck w.T j) b (k m)) →
        w.Low a b k
  lower {g : Rise l Unit} {a : District g} {M} {s : Coffer g M} {P : Province l} {u : Gallery P} :
    a.Sound D H → a.Cut s → a.Shows H u →
    ∀ K f j q b n (C ε : ℝ), 0 < ε →
      ∃ R : Finset (M × Lift),
        ∀ w : Dose o l, Tested a K f j q b w → w.qty ≤ C →
        ∀ v, (∀ m ∈ R, w.Bought ((s.mint m).fleck w.T j) b v) →
          w.High a b ε (a.site u n) j v

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree

/-!
Reachable sigil words; epoch ticket tools.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {I : Type} {U : UFrame I} {f : Face} {q b : ℚ}

abbrev qty (A : Badges) : ℝ := ∑ c ∈ A, (c.q : ℝ)

/-- At a particular epoch. -/
structure Ticket (V : UFrame I) (f : Face) (q b : ℚ) (w : I → Sigils)
    (A : Badges) (z : I → Badge → ℕ) : Prop where
  eqn : ∀ᶠ i in V.f, w i = A.withZoom (z i)
  on : Terrain.On V f A z
  mild : ∀ b ∈ A, b.exp < 1
  live : XP.Live f q A.width b

/-- Through the gallery. -/
structure OpenYear (d : Deck U) (f : Face) (q b : ℚ) (w : I → Sigils) : Prop where
  order : ∃ C, ∀ᶠ i in U.f, qty (w i).forget ≤ C
  epic : ∀ᶠ i in U.f, ∃ A z, Ticket (d.epoch.inn i) f q b w A z

variable {d : Deck U} {w : I → Sigils} {A : Badges} {z : I → Badge → ℕ}

lemma qty_eq (A : Badges) (h : A.face ⊆ f) :
    qty A = ↑(∑ c ∈ f, A.width c) := by
  unfold qty Badges.width
  rw [Finset.sum_comm (s := f), Rat.cast_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have : b.col ∈ f := h (Finset.mem_image_of_mem _ hb)
  simp [Badge.width, this]

lemma qty_bound (on : Terrain.On U f A z) (l : XP.Live f q A.width b) :
    (b : ℝ) ≤ q * qty A := by
  rw [qty_eq A on.face, ← Rat.cast_mul]
  exact Rat.cast_le.mpr l.le

lemma nonempty_badges (l : XP.Live f q A.width b) (p : 0 < b) : A.Nonempty := by
  by_contra e
  have h := l.le
  rw [Finset.not_nonempty_iff_eq_empty.mp e] at h
  simp [XP.cap, Badges.width] at h
  exact (not_le.mpr p) h

lemma slots_badges (on : Terrain.On U f A z) (l : XP.Live f q A.width b)
    (p : 0 < b) {j} (e : f.slots = {j}) : A.slots = {j} := by
  have ne : A.slots.Nonempty := (nonempty_badges l p).image _
  have sub : A.slots ⊆ {j} := e ▸ on.slots
  obtain ⟨n,nm⟩ := ne
  exact sub.antisymm (Finset.singleton_subset_iff.mpr
    ((Finset.mem_singleton.mp (sub nm)) ▸ nm))

lemma Ticket.nonempty (h : Ticket U f q b w A z) (p : 0 < b) : A.Nonempty :=
  nonempty_badges h.live p

lemma Ticket.serial (h : Ticket U f q b w A z) (p : 0 < b) :
    Tendsto (fun i => (w i).serial) U.f atTop := by
  apply (h.on.flight.serial (h.nonempty p)).congr'
  filter_upwards [h.eqn] with i e
  exact congrArg _ e.symm

lemma Ticket.qty (h : Ticket U f q b w A z)
    {C} (le : ∀ᶠ i in U.f, qty (w i).forget ≤ C) : qty A ≤ C := by
  obtain ⟨i,e,c⟩ := (h.eqn.and le).exists
  rwa [e,Badges.forget_withZoom] at c

lemma OpenYear.serial (h : OpenYear d f q b w) (p : 0 < b) :
    Tendsto (fun i => (w i).serial) U.f atTop := by
  intro _ s
  apply d.epoch.eventually_iff.mpr
  filter_upwards [h.epic] with i hi
  obtain ⟨_,_,t⟩ := hi
  exact t.serial p s

lemma OpenYear.qty (h : OpenYear d f q b w) :
    ∃ C, ∀ᶠ i in U.f, ∀ {A z}, Ticket (d.epoch.inn i) f q b w A z → qty A ≤ C := by
  obtain ⟨C,c⟩ := h.order
  refine ⟨C,?_⟩
  filter_upwards [d.epoch.eventually_iff.mp c] with i hi
  exact fun t => t.qty hi

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree

/-!
Point caps installed in a Clinic. A stationary point epoch coming up to
Morning strength can have its Wax interpreted via a settled lease.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

def Balm (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} {T : I → Terrain l y} {t : Terrain l y}
    {f j A z q b} {φ : Fleck (fun i => (T i).venue) j},
    Terrain.Fits f t → Terrain.Climate U f T t →
    Terrain.On U f A z → (∀ c ∈ A, c.exp < 1) →
    XP.Live f q A.width b → 0 < b →
    Morning D U T f φ q →
    ∃ (h : (Terrain.cap o T t z A).Valid U) (r : ℝ),
      ↑b < r ∧ (Terrain.lease o T t z A φ).Settled h r

variable {I : Type} {U : UFrame I} {w : I → Sigils}
  {y : ℕ → S.QuakeShape} {T : I → Terrain l y} {t : Terrain l y}
  {f : Face} {j : ℕ} {A : Badges} {z : I → Badge → ℕ} {q b : ℚ}
  {φ : Fleck (fun i => (T i).venue) j}
  {D : Daylight S}

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Ticket.ci (h : Ticket U f q b w A z) (p : 0 < b) : U.CI :=
  ⟨_, h.serial p⟩

lemma Balm.ticket (h : Balm o l D) (ft : Terrain.Fits f t)
    (tc : Terrain.Climate U f T t)
    (a : Ticket U f q b w A z) (p : 0 < b)
    (m : Morning D U T f φ q) :
    Query.Pass U.f
      (fun i => Terrain.wax o (T i) φ.blot (φ.center i) b (w i))
      (fun i => Terrain.signet o (T i) φ.blot (φ.center i) b (w i)) := by
  have := a.ci p
  obtain ⟨_, _, hi, s⟩ := h ft tc a.on a.mild a.live p m
  have rd := s.redeemable ⟨by exact_mod_cast p,hi⟩
  have signet := Terrain.signet_redeems rd (a.nonempty p) a.on.flight
  have wax := (Terrain.pass_wax rd _).mpr signet
  intro n
  filter_upwards [a.eqn, wax n] with i e paid
  rw [e]; exact paid

namespace Dose
variable (x : Dose o l)

abbrev lease (φ : x.Fleck j) := Terrain.lease o x.T x.t x.z x.A φ

def Covered (φ : x.Fleck j) (b : ℝ) : Prop :=
  0 < b ∧ ∃ (h : x.cap.Valid x.U) (r : ℝ), b < r ∧ (x.lease φ).Settled h r

end Dose

variable {g : Rise l Unit} {a : District g} {K : Set S.clock.Color}
  {x : Dose o l}

lemma Balm.covers (h : Balm o l D) (r : Tested a K f j q b x) {φ : x.Fleck j}
    (m : Morning D x.U x.T f φ q) : x.Covered φ b :=
  ⟨by exact_mod_cast r.pos, h r.fits r.climate r.on r.mild r.tier r.pos m⟩

omit [VelocityKit] [Serre.Available]

lemma Tested.ticket (r : Tested a K f j q b x) :
    Ticket x.U f q b x.word x.A x.z :=
  ⟨Eventually.of_forall fun _ => rfl,r.on,r.mild,r.tier⟩

lemma Tested.ci (r : Tested a K f j q b x) : x.U.CI := r.ticket.ci r.pos

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
