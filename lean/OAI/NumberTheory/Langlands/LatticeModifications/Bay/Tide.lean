module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Bend.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Tick
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# The ride from chord coverage to price convexity

Poster billing converts pointwise coverage into values, when the
register has depth (the tide is high). Reviews inside one annual ride;
the annual quantifier comes last.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay
open Filter Worth Supply Custodian
open scoped _root_.Topology

variable {X : Type*} {a a' : X → ℝ} {c : ℝ}

/-- Uniformly cheap. -/
def Gold (c : ℝ) (a : X → ℝ) : Prop :=
  ∀ x, a x ∈ Set.Icc 0 c

lemma Gold.nonneg (h : Gold c a) : 0 ≤ a := fun x => (h x).1

lemma Gold.le (h : Gold c a) (x) : a x ≤ c := (h x).2

lemma Gold.mono (h : Gold c a) {r : ℝ} (e : c ≤ r) : Gold r a :=
  fun x => ⟨(h x).1, (h x).2.trans e⟩

lemma Gold.sup (h : Gold c a) (h' : Gold c a') : Gold c (a ⊔ a') :=
  fun x => ⟨(h x).1.trans le_sup_left, sup_le (h.le x) (h'.le x)⟩

lemma Gold.tick {f : ℝ → X → ℝ} {T} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Set.Icc 0 T, Gold c (f t)) (h : Tick T f a) : Gold c a :=
  fun x => ⟨((hf T ⟨hT,le_rfl⟩) x).1.trans (h.le x),
    h.bound c (fun t ht => (hf t ht).le) x⟩

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {H : Fleet R p}

section ride

variable {fit : l.Quake → Prop} {d : Ride H fit} {A : Badges}

lemma Gold.tendsto (ha : Gold c a) (site : ∀ i, d.r.poses A i → X)
    (x : d.U.Sky (d.r.poses A)) :
    Tendsto (fun e => a (site e.1 e.2)) x.f (𝓝 (d.headline site a x)) :=
  d.tendsto_headline site ha.nonneg ha.le x

variable {g : d.I → Mirror.Gear} {b : Books g} [Serre.Available.{0}]

/-- Inside one annual ride: maximum price of interest is c,
with enough extra room to boost the posters by 1. -/
structure Tide (site : ∀ i, d.r.poses A i → X) (k : d.Train g b) (c : ℝ) : Prop where
  rise : Ride.Rise k
  sub : A ⊆ d.mask
  ne : A.Nonempty
  deep : (d.journal site k).crate.Deep (c+1)

namespace Tide

variable {site : ∀ i, d.r.poses A i → X} {k : d.Train g b} (w : Tide site k c)

include w

lemma valid : d.box.valid A :=
  w.rise.base.valid A w.sub

lemma room (ha : Gold c a) : (d.journal site k).crate.Room a :=
  ⟨ha.nonneg, _, w.deep, fun x => (ha.le x).trans (le_add_of_nonneg_right zero_le_one)⟩

lemma prints (ha : Gold c a) : d.Prints site k w.valid a :=
  w.rise.prints w.sub w.ne (w.room ha)

/-- Price implication. -/
def Pays (a a' : X → ℝ) : Prop :=
  (d.box.surface A w.valid).Covers (d.poster site w.valid a) (d.r.Home d.U A)
    (d.headline site a')

lemma pays_of_ge (ha : Gold c a) (ha' : Gold c a') (h : a' ≤ a) :
    w.Pays a a' :=
  (w.prints ha).forms.covers.down fun x _ =>
    le_of_tendsto_of_tendsto' (ha'.tendsto site x) (ha.tendsto site x) fun _ => h _

lemma pays_sup (ha : Gold c a) (ha' : Gold c a') (pay : w.Pays a a') :
    w.Pays a (a ⊔ a') := by
  intro x hx
  have e : d.headline site (a ⊔ a') x = _ :=
    tendsto_nhds_unique ((ha.sup ha').tendsto site x)
      ((ha.tendsto site x).max (ha'.tendsto site x))
  rw [e]
  rcases max_choice (d.headline site a x) (d.headline site a' x) with h | h
  · rw [h]; exact (w.prints ha).forms.covers x hx
  · rw [h]; exact pay x hx

lemma same_price (ha : Gold c a) (ha' : Gold c a') (le : a ≤ a') (pay : w.Pays a a') :
    (d.journal site k).crate.value a = (d.journal site k).crate.value a' := by
  rw [(w.prints ha).value, (w.prints ha').value,
    le_antisymm ((w.prints ha).forms.le (w.pays_of_ge ha' ha le)) ((w.prints ha').forms.le pay)]

lemma gain_sup_zero (ha : Gold c a) (ha' : Gold c a') (pay : w.Pays a a') :
    (d.journal site k).gain a (a ⊔ a') = 0 :=
  sub_eq_zero.mpr (w.same_price ha (ha.sup ha') le_sup_left (w.pays_sup ha ha' pay)).symm

lemma same_full (ha : Gold c a) (ha' : Gold c a') (le : a ≤ a') (pay : w.Pays a a') :
    ∃ E, (d.journal site k).Full a E ∧ (d.journal site k).Full a' E := by
  have price := w.same_price ha ha' le pay
  have fiscal := w.rise.journal_fiscal (site := site) w.sub w.ne
  have healthy := fiscal.special.healthy
  obtain ⟨E, he⟩ := fiscal.exists_full (w.room ha')
  refine ⟨E, ?_, he⟩
  unfold Register.Full at *
  refine healthy.full (w.room ha) (he.pays.anti le) fun ε hε => ?_
  rw [price]
  exact (he.limit healthy (w.room ha')).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε))

structure Moon (T : ℝ) (f : ℝ → X → ℝ) : Prop where
  pos : 0 ≤ T
  cheap : ∀ t ∈ Set.Icc 0 T, Gold c (f t)
  bend : Bend (d.box.surface A w.valid) (d.r.Home d.U A)
    (fun t => d.headline site (f t)) T

namespace Moon

variable {w} {f : ℝ → X → ℝ} {T : ℝ} (m : w.Moon T f)

include m

lemma last : Gold c (f T) :=
  m.cheap T ⟨m.pos,le_rfl⟩

lemma nest {t} (ht : 0 ≤ t) (hle : t ≤ T) : w.Pays (f T) (f t) :=
  m.bend.nest ht hle le_rfl (w.prints m.last).forms.covers

theorem nest_full {t} (ht : 0 ≤ t) (hle : t ≤ T) :
    ∃ E, (d.journal site k).Full (f T) E ∧ (d.journal site k).Full (f T ⊔ f t) E :=
  w.same_full m.last (m.last.sup (m.cheap t ⟨ht,hle⟩)) le_sup_left
    (w.pays_sup m.last (m.cheap t ⟨ht,hle⟩) (m.nest ht hle))

lemma tick (h : Tick T f a) : w.Pays (f T) a := by
  intro x hx
  apply Surface.close'
  intro c hc
  obtain ⟨t,⟨ht,hle⟩,hlt⟩ := Tick.lim x.ultra (fun e => site e.1 e.2) h
    (fun t ht => (m.cheap t ht).tendsto site x)
    ((Gold.tick m.pos m.cheap h).tendsto site x) c hc
  exact Surface.down' _ (m.nest ht hle x hx) hlt.le

theorem tick_full (h : Tick T f a) :
    ∃ E, (d.journal site k).Full (f T) E ∧ (d.journal site k).Full a E :=
  w.same_full m.last (Gold.tick m.pos m.cheap h) h.le (m.tick h)

theorem convex :
    ConvexOn ℝ (Set.Icc 0 T) (fun t => (d.journal site k).crate.value (f t)) := by
  refine (m.bend.convex (fun t => d.poster site w.valid (f t))
    (fun t ht => (w.prints (m.cheap t ht)).forms) ?_ ?_ ⊥).congr ?_
  · intro t ht
    have h := m.cheap t ⟨ht.1.le,ht.2.le⟩
    exact ⟨c, fun x _ => le_of_tendsto' (h.tendsto site x) fun _ => h.le _⟩
  · intro t ht
    have h := m.cheap t ⟨ht.1.le,ht.2.le⟩
    have h' : Gold (c+1) (fun x => f t x + 1) :=
      fun x => ⟨add_nonneg (h x).1 zero_le_one, add_le_add_left (h.le x) _⟩
    have p : d.Prints site k w.valid (fun x => f t x + 1) :=
      w.rise.prints w.sub w.ne ⟨h'.nonneg, _, w.deep, h'.le⟩
    exact ⟨1, one_pos, _, p.forms.congr fun x _ =>
      tendsto_nhds_unique (h'.tendsto site x) ((h.tendsto site x).add_const 1)⟩
  · intro t ht
    dsimp only
    rw [(w.prints (m.cheap t ht)).value]
    exact Snapshot.gap_bot _

theorem cuts {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (he : t+s+s ≤ T) :
    (d.journal site k).gain (f t) (f (t+s)) ≤
      (d.journal site k).gain (f (t+s)) (f (t+s+s)) := by
  have h := m.convex.2 ⟨ht,by linarith⟩ (show t+s+s ∈ Set.Icc 0 T from ⟨by linarith,he⟩)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*t+1/2*(t+s+s) = t+s by ring] at h
  unfold Register.gain
  linarith only [h]

end Moon
end Tide
end ride

open PIT

variable {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I} {M : Machine I} {q : Lamps M} {h : Holders q}
  {b : Books h.gears} {P : Parade H t b}

/-- High tide, on every applicable annual ride. Rewrite the register by
`Prints.reg_day` there. -/
theorem tide [Serre.Available.{0}] {D : Deck U} {Z : Finset ℕ} {f : Face}
    {site : {A : Finset ℕ} → A = Z → t.venue.Pose A → X} {z : Booklet h b X}
    (bas : Bases H l) (pr : P.Prints f Z site z) (ready : P.Ready D) (hc : 0 ≤ c) :
    ∀ᶠ i in U.f, ∀ A, payOK f (D.tray i) A →
      ∃ (o : P.Day D i) (e : A.slots = Z),
        Tide (A := A) (fun _ => site e) o.train c := by
  filter_upwards [ready.days, pr.deep ready (add_nonneg hc zero_le_one)] with i o hi A hA
  have l := pr.listed hA
  refine ⟨o, l.slots, o.rise bas, hA.subset, l.ne, ?_⟩
  rw [← pr.reg_day o hA]
  exact hi A hA

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
