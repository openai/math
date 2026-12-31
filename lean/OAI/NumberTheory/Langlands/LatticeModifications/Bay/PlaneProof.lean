module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.PlaneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Mast
import all OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Spike
import all OAI.NumberTheory.Langlands.LatticeModifications.Anchor.TubeProof

/-!
# The centered chord bill

We use two private helpers from the Anchor argument
(`margin` and `movePair`); no need to change that API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {F : Type} [Field F] [NumberField F]
  {p : Nat.Primes} {S : FieldSetup F} {l : S.Scope p} {s : Spire l}

/-!
## Germ

Centered contact windows: labels fixed, strings moving as a pair.
-/

section

open Filter Wall FieldSetup.Scope.Quake Tags.String

structure Window (s : Spire l) where
  balanced : s.Balanced
  sane : s.Sane
  side : Bool
  mask : Worth.Mask S
  centers : Set s.q.Pair
  t : ℝ
  pos : 0 < t

namespace Window

variable (w : Window s)

def Hit (h : ℝ) (x : Bool → s.q.Pair) : Prop :=
  (∃ g ∈ w.mask, (x false).Link (x true) s.w w.t g) ∧
    ∃ z ∈ w.centers, Gold.SameBall s.q (x w.side) z h

lemma hit_down {x h k} (le : h ≤ k) (hit : w.Hit k x) : w.Hit h x := by
  rcases hit with ⟨a, z, hz, b⟩
  exact ⟨a, z, hz, b.mono le⟩

abbrev c := s.q.oneScene false w.balanced

def d : (s.q.oneShape false w.balanced).Depths :=
  fun _ j => (s.q.arr false).boxSpeed p s.w j * w.t

lemma native : w.d.Native :=
  fun _ => (((s.q.arr false).boxSpeed_fast p.property.pos w.sane.native).scale w.pos).toNative

def raw (x : Bool → s.q.Pair) : w.c.duo.Strings :=
  fun i => (x i.1).string false

abbrev bend := w.c.bend w.d w.side

lemma bend_down (z) : Antitone (w.bend z) :=
  fun _ _ le _ hx => ⟨w.c.antitone_ball z le hx.1, hx.2⟩

lemma backdrop {h x} (hit : w.Hit h x) :
    ∃ z, w.raw x ∈ w.bend z h ∧ ∀ k y,
      (∀ i, (y i).label = (x i).label) → w.raw y ∈ w.bend z k → w.Hit k y := by
  rcases hit with ⟨⟨g, hg, a⟩, z, hz, l, b⟩
  obtain ⟨e, a⟩ := Pair.link_iff.mp a
  refine ⟨fun _ => z.string false,
    ⟨fun () => b.symm, fun () => a⟩, ?_⟩
  intro k y label wall
  refine ⟨⟨g, hg, Pair.link_iff.mpr ⟨?_, wall.2 ()⟩⟩, z, hz, (label _).trans l, ?_⟩
  · rw [label, label, e]
  exact (wall.1 ()).symm

lemma see_center {z x h r} (wall : w.raw x ∈ w.bend z h)
    (le : r ≤ h) (lo : Shape.Depths.const r ≤ w.d) (i) :
    Synch r (z ()) ((x i).string false) := by
  have root := w.c.antitone_ball z le wall.1
  have duo := wall.2.mono lo
  have spoke : w.c.Near (.const r)
      (Scene.mate (w.raw x) w.side) (Scene.mate (w.raw x) i) := by
    cases w.side <;> cases i
    · rfl
    · exact duo
    · exact duo.symm
    · rfl
  exact link_iff.mpr (Scene.Near.trans root spoke ())

/-- A small window only moves both strings a short distance. -/
def Tight (h r : ℝ) : Prop :=
  ∀ ⦃z x y⦄, w.raw x ∈ w.bend z h → w.raw y ∈ w.bend z h →
    ∀ i, Synch r ((x i).string false) ((y i).string false)

lemma tight {h} (pos : 0 < h) : ∀ᶠ m : ℕ in atTop, w.Tight h ((m : ℝ) + 1)⁻¹ := by
  have ev (r : ℝ) (p : 0 < r) : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ ≤ r :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually
        (ge_mem_nhds p)
  have d : ∀ᶠ m : ℕ in atTop, ∀ j, ((m : ℝ) + 1)⁻¹ ≤ w.d () j :=
    eventually_all.mpr fun j => ev _ ((w.native ()).pos j)
  filter_upwards [ev h pos, d] with _ e d
  intro z x y hx hy i
  exact Synch.trans (Synch.symm (w.see_center hx e (fun () => d) i))
    (w.see_center hy e (fun () => d) i)

end Window

end

/-!
## Seats

Move both slots together over a centered window. Arc following
the pair of strings travels in each slot; the daymap tested
on those motions yields weak superharmonicity on pair space.
-/

section

open Wall Gale FieldSetup.Scope.Quake

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

/-- Two occupied slots. -/
structure Seats (s : Spire l) (v : Venue l y) (Z : Finset ℕ) where
  slot : Bool → Z
  bij : Function.Bijective slot
  at_slot i : v.quake (slot i) = s.q

namespace Seats

variable (d : Seats s v Z) {w : Window s}

def part (P : v.Pose Z) (i : Bool) : s.q.Pair :=
  Spire.castPair (d.at_slot i) (P.pair (d.slot i))

lemma label (P) (i) : (d.part P i).label = P.label (d.slot i) :=
  Spire.castPair_label ..

def raw (w : Window s) (P : v.Pose Z) :=
  w.raw (d.part P)

/-- Rotate both strings but stay at the same labels and offset. -/
structure Swings (P Q : v.Pose Z) : Prop where
  label i : (d.part Q i).label = (d.part P i).label
  offset : Q.offset = P.offset

structure Reach (w : Window s) (P : v.Pose Z)
    (g : w.c.duo.Strings → v.Pose Z) : Prop where
  swings x : d.Swings P (g x)
  reads x : d.raw w (g x) = x
  sees : g (d.raw w P) = P

lemma install (P : v.Pose Z) (a : Bool → s.q.Pair) :
    ∃ Q : v.Pose Z, Q.offset = P.offset ∧ ∀ i, d.part Q i = a i := by
  have step (z : Z) :
      ∃ b : (v.quake z).Pair, ∀ i (h : v.quake z = s.q),
        d.slot i = z → Spire.castPair h b = a i := by
    obtain ⟨i, rfl⟩ := d.bij.2 z
    obtain ⟨b, h⟩ := (Spire.castPair (d.at_slot i)).surjective (a i)
    exact ⟨b, fun j _ e => h.trans (congrArg a (d.bij.1 e).symm)⟩
  choose b hb using step
  exact ⟨⟨b, P.offset⟩, rfl, fun i => hb _ i _ rfl⟩

lemma exists_reach (w : Window s) (P : v.Pose Z) : ∃ g, d.Reach w P g := by
  have step (x) : ∃ Q, d.Swings P Q ∧ d.raw w Q = x ∧ (x = d.raw w P → Q = P) := by
    by_cases e : x = d.raw w P
    · exact ⟨P, ⟨fun _ => rfl, rfl⟩, e.symm, fun _ => rfl⟩
    choose a ha using fun i =>
      (ordinary_complete w.sane.ordinary false).surjective ⟨x (i, ()), (d.part P i).label⟩
    obtain ⟨Q, off, h⟩ := d.install P a
    refine ⟨Q, ⟨fun i => ?_, off⟩, ?_, fun h => (e h).elim⟩
    · rw [h]; exact congrArg Site.label (ha i)
    · funext ⟨i, ()⟩
      unfold raw Window.raw
      rw [h]
      exact congrArg Site.string (ha i)
  choose g s r t using step
  exact ⟨g, s, r, t _ rfl⟩

lemma Swings.labels {d : Seats s v Z} {P Q} (h : d.Swings P Q) : Q.label = P.label := by
  funext z
  obtain ⟨i, rfl⟩ := d.bij.2 z
  rw [← d.label, h.label, d.label]

private lemma split_arc {X : Sheet p} (a : w.c.duo.FlatArc X.A) (i : Bool) :
    ∃ b : w.c.FlatArc X.A, ∀ z, b.strings z () = a.strings z (i, ()) := by
  have flat : Scene.Tune.Flat (C := w.c) (Q := l.field.perf X.A) (fun k => a.tune (i, k)) := by
    obtain ⟨r, pos, x, h⟩ := a.flat
    exact ⟨r, pos, (fun k => x (i, k)),
      fun k => h.data (i, k), fun k => h.close (i, k)⟩
  exact ⟨⟨_, flat⟩, fun z => rfl⟩

private lemma travels_cast {q r : l.Quake} (e : q = r) {X : Sheet p} {n}
    {g : X.Pt → q.Pair} :
    Travels r X 0 n (Spire.castPair e ∘ g) → Travels q X 0 n g := by
  cases e
  exact id

lemma Reach.flat {d : Seats s v Z} {P g} (reach : d.Reach w P g)
    {allow C n u} (day : Daymap (v := v) (Z := Z) allow 0 C n u)
    {B} (ok : ∀ x ∈ B, g x ∈ allow) :
    w.c.duo.FlatWS (u ∘ g) B := by
  intro R _ _ _ _ _ _ curve arc good
  let X := Sheet.of (p := p) R
  let f := g ∘ arc.strings
  have s (z) : d.Swings P (f z) := reach.swings _
  have tr (k : Z) : Travels (v.quake k) X 0 n (fun z => (f z).pair k) := by
    obtain ⟨i, rfl⟩ := d.bij.2 k
    apply travels_cast (d.at_slot i)
    obtain ⟨a, h⟩ := split_arc (X := X) arc i
    refine Or.inr ⟨w.sane.ordinary, w.balanced, a.path,
      a.harbor.mono le_rfl (Nat.zero_le _), fun z => ?_⟩
    exact (h z).trans (congrFun (reach.reads _).symm (i, ()))
  obtain ⟨pot, psh, est⟩ := day X 0 ⟨le_rfl, le_rfl⟩ f
    (fun x y => (s x).labels.trans (s y).labels.symm)
    (fun x y => (s x).offset.trans (s y).offset.symm) tr
    (fun z => ok _ (good z))
  have eq : u ∘ f = pot := funext fun x => by simpa [sub_eq_zero] using est x
  rw [← eq] at psh
  exact psh curve

end Seats

end

/-!
## Forecast

One ray-day test interpolates up to the forecast error
on the lower threshold. Both slots move on the quay
because the window is tight.
-/

section

open Wall Gale Anchor Tags.String FieldSetup.Scope.Quake

private def Bound (m : ℕ) (q : l.Quake) (x : q.Pair) :=
  x.Tier m ∧ x.Anchored ((m : ℝ) + 1)⁻¹ m

private lemma cast_bound {m} {q r : l.Quake} (e : q = r) {x} :
    Bound m r (Spire.castPair e x) ↔ Bound m q x := by
  cases e; exact Iff.rfl

variable {Y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l Y} {A : Badges} {i : I}
  {w : Window s}

private lemma move {d : Seats s (r.v i) A.slots} {P Q}
    {h : ℝ} {m : ℕ} (tight : w.Tight h ((m : ℝ) + 1)⁻¹)
    (sw : d.Swings P Q) (p : r.Quay A m i P)
    {z} (hp : d.raw w P ∈ w.bend z h) (hq : d.raw w Q ∈ w.bend z h) :
    r.Quay A m i Q := by
  have ok (k) : Bound m _ (Q.pair k) := by
    obtain ⟨j, rfl⟩ := d.bij.2 k
    have b : Bound m _ (d.part P j) :=
      (cast_bound _).mpr ⟨p.1.tier _, p.2 _⟩
    exact (cast_bound _).mp (Anchor.movePair w.sane.ordinary (sw.label j)
      (tight hp hq j) b.1 b.2)
  exact ⟨⟨fun k => (ok k).1, by intro g hg; rw [sw.offset]; exact p.1.inside g hg⟩,
    fun k => (ok k).2⟩

variable {d : ∀ i, Seats s (r.v i) A.slots}

def curtain (w : Window s) (d : ∀ i, Seats s (r.v i) A.slots)
    (h : ℝ) : Set (Σ i, r.poses A i) :=
  {x | w.Hit h ((d x.1).part x.2)}

lemma curtain_step [MatchAPI] (api : Scene.BendAPI)
    {x y θ} (hx : 0 < x) (hy : 0 < y) (ht : θ ∈ Set.Icc 0 1)
    {m : ℕ} (tight : w.Tight (min x y) ((m : ℝ) + 1)⁻¹)
    {rain votes H ε} (fc : Forecast (r.v i) A.slots rain (r.AllowsMark A m i) votes H 0 ε m)
    {a b} (left : Perch m rain (curtain w d x) a) (right : Perch m rain (curtain w d y) b)
    {P} (p : r.Quay A m i P) (hit : ⟨i, P⟩ ∈ curtain w d (mid θ x y)) :
    mid θ a b ≤ rain P + 2 * ε * H := by
  obtain ⟨z, wall, step⟩ := w.backdrop hit
  obtain ⟨g, reach⟩ := (d i).exists_reach w P
  obtain ⟨u, est, day⟩ := fc.daymap le_rfl
  have mn : min x y ≤ mid θ x y := by
    unfold mid
    linear_combination
      mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr ht.2) +
      mul_le_mul_of_nonneg_left (min_le_right x y) ht.1
  have on q (h : q ∈ w.bend z (min x y)) : r.Quay A m i (g q) :=
    move tight (reach.swings q) p (w.bend_down z mn wall) (by rw [reach.reads]; exact h)
  have bound {k c} (le : min x y ≤ k) (hi : Perch m rain (curtain w d k) c)
      (q) (h : q ∈ w.bend z k) : c - ε * H ≤ u (g q) := by
    have quay := on q (w.bend_down z le h)
    have rebound : (d i).raw w (g q) ∈ w.bend z k := by rw [reach.reads]; exact h
    have low := hi _ quay (step k _ (reach.swings q).label rebound)
    linear_combination low + (abs_le.mp (est _ quay.1.mark)).1
  have arc := api.accord w.native hx hy ht
    (reach.flat day fun q h => (on q h).1.mark)
    (bound (min_le_left ..) left) (bound (min_le_right ..) right)
    ((d i).raw w P) wall
  rw [Function.comp_apply, reach.sees] at arc
  unfold mid
  linear_combination arc + (abs_le.mp (est _ p.1.mark)).2

end

/-!
## Curtain

Tested prices interpolate: combine endpoint witnesses along one
beacon ray and tighten the window deep in the quay. Includes
zero-depth endpoint by continuity of the bound, not the ball.
-/

section

open Filter _root_.Topology Anchor Capsule Wall

variable {Y : ℕ → S.QuakeShape} {I : Type}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
  {r : Station I l Y} {A : Badges} {U : UFrame I}
  {c : Capsule C (r.poses A)} {hc : c.Valid U} {v : Viewport U}
  {w : Window s} {d : ∀ i, Seats s (r.v i) A.slots}
  {g : (c.sound v).Pic (c.bus v)}
  [MatchAPI] [BeaconAPI.{0}] [U.CI] (api : Scene.BendAPI)
  {votes : Gale.Arrays S A.slots} (gales : r.Climate U A c (r.AllowsMark A) votes)
  {x y a b θ : ℝ}

include api gales

private lemma chord_pos (hx : 0 < x) (hy : 0 < y) (ht : θ ∈ Set.Icc 0 1)
    (left : Tested c hc v g (curtain w d x) a) (right : Tested c hc v g (curtain w d y) b) :
    Tested c hc v g (curtain w d (mid θ x y)) (mid θ a b) := by
  intro z hz
  by_contra fail
  obtain ⟨H, hH, aH, bH, mH⟩ : ∃ H, 0 < H ∧ a ≤ H ∧ b ≤ H ∧ mid θ a b ≤ H :=
    ⟨max (max a b) (max (mid θ a b) 1), by grind⟩
  obtain ⟨V, beacon⟩ := exists_beacon c v hc g H hH
  obtain ⟨n, lo, lt, ev⟩ := low_home beacon fail mH hz.1
    (T := fun i P => (⟨i, P⟩ : Σ i, r.poses A i) ∈ curtain w d (mid θ x y)) hz.2
  obtain ⟨ε, pos, rich⟩ := Anchor.margin (H := H) lt
  obtain ⟨m, le, tight⟩ := ((eventually_ge_atTop n).and (w.tight (lt_min hx hy))).exists
  suffices ∀ᶠ _ in V.f, False by exact this.exists.choose_spec
  filter_upwards [ev,
    left.perch beacon aH (sub_lt_self _ pos) m,
    right.perch beacon bH (sub_lt_self _ pos) m,
    Beacon.forecast beacon hH gales m ε pos 0] with q low a' b' fc
  obtain ⟨P, p, hit, low⟩ := low
  have hi := curtain_step api hx hy ht tight (fc 0 (by simp)).some a' b' (p.mono le) hit
  unfold mid at hi
  apply (mul_lt_mul_of_pos_left rich (v.width_pos q.1)).not_ge
  linear_combination hi + low.le

private lemma chord_le (hx : 0 ≤ x) (le : x ≤ y) (ht : θ ∈ Set.Icc 0 1)
    (left : Tested c hc v g (curtain w d x) a) (right : Tested c hc v g (curtain w d y) b) :
    Tested c hc v g (curtain w d (mid θ x y)) (mid θ a b) := by
  rcases ht.1.eq_or_lt with rfl | tp
  · simpa [mid] using left
  rcases le.eq_or_lt with rfl | lt
  · rw [show mid θ x x = x by unfold mid; ring]
    intro z hz
    rcases le_max_iff.mp (mid_max a b ht) with h | h
    · exact (left z hz).down h
    · exact (right z hz).down h
  intro z hz
  apply Surface.close'
  intro e he
  have cg : ContinuousAt (fun t => mid t a b) θ := by unfold mid; fun_prop
  have ev : ∀ᶠ t in 𝓝[<] θ, t ∈ Set.Ioo 0 θ := Ioo_mem_nhdsLT tp
  obtain ⟨t, ⟨tp, tθ⟩, high⟩ := (ev.and
    ((cg.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds he))).exists
  have delta := mul_pos (sub_pos.mpr tθ) (sub_pos.mpr lt)
  have lo : mid t (x + (θ - t) * (y - x)) y ≤ mid θ x y := by
    unfold mid
    linear_combination (mul_pos tp delta).le
  apply Surface.bears.down _ (show e < mid t a b from high).le
  refine chord_pos api gales (add_pos_of_nonneg_of_pos hx delta) (hx.trans_lt lt)
    ⟨tp.le, tθ.le.trans ht.2⟩ ?_ right z
      ⟨hz.1, U.sees_mono (fun _ => w.hit_down lo) hz.2⟩
  exact fun x p => left x
    ⟨p.1, U.sees_mono (fun _ => w.hit_down (le_add_of_nonneg_right delta.le)) p.2⟩

lemma curtain_chord (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : θ ∈ Set.Icc 0 1)
    (left : Tested c hc v g (curtain w d x) a) (right : Tested c hc v g (curtain w d y) b) :
    Tested c hc v g (curtain w d (mid θ x y)) (mid θ a b) := by
  rcases le_total x y with le | le
  · exact chord_le api gales hx le ht left right
  have eq x y : mid θ x y = mid (1 - θ) y x := by unfold mid; ring
  rw [eq x y, eq a b]
  exact chord_le api gales hy le ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ right left

end

/-!
## Proof

Centered chord bill in a parade station.
-/

section

open Filter Wall Anchor Worth Custodian

variable {Y : ℕ → S.QuakeShape}

def seats {v : Venue l Y} (h : s.Stays v) {Z} (e : Z = s.slots) (diff : s.x ≠ s.y) :
    Seats s v Z where
  slot i := ⟨s.slot i, e.symm ▸ s.slot_mem i⟩
  bij := by
    subst Z
    constructor
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact (diff (congrArg Subtype.val h)).elim
      · exact (diff (congrArg Subtype.val h.symm)).elim
      · rfl
    · rintro ⟨i, hi⟩
      simp [Spire.slots] at hi
      rcases hi with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  at_slot i := h.at_slot i

def Seats.site {v : Venue l Y} {Z} (d : Seats s v Z) (P : v.Pose Z) : s.Pair :=
  (d.part P false, d.part P true)

namespace Window

variable (w : Window s)

abbrev fee := plane s w.side w.mask w.centers w.t

lemma bounds {f} (hf : 0 ≤ f) (x u P) : w.fee f x u P ∈ Set.Icc u (f + u) := by
  classical
  suffices ∀ (p : Prop) [Decidable p], (if p then f else 0) + u ∈ Set.Icc u (f + u) from this _
  intro p _
  split
  · exact ⟨le_add_of_nonneg_left hf, le_rfl⟩
  · exact ⟨(zero_add _).ge, add_le_add hf le_rfl⟩

lemma gold {f u σ} (hf : 0 ≤ f) (hu : 0 ≤ u) (le : u ≤ σ) (x) :
    Gold (f + σ) (w.fee f x u) :=
  fun P => ⟨hu.trans (w.bounds hf x u P).1, (w.bounds hf x u P).2.trans (add_le_add le_rfl le)⟩

open Classical in
lemma fee_site {v : Venue l Y} {Z} (d : Seats s v Z) (P : v.Pose Z) (f x u) :
    w.fee f x u (d.site P) = (if w.Hit x (d.part P) then f else 0) + u := by
  unfold fee plane Seats.site Hit
  cases w.side <;> congr

end Window

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  [Serre.Available.{0}] [MatchAPI] [BeaconAPI.{0}]
  (api : Scene.BendAPI) (cyc : H.Cyclones.{0} l)

include api cyc

section
variable {d : Bus H l} {A : Badges}
  {g : d.I → Mirror.Gear} {b : Books g} {k : d.Train g b}

lemma charge (w : Window s) (q : ∀ i, Seats s (d.r.v i) A.slots)
    {f x y u v θ : ℝ} (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : θ ∈ Set.Icc 0 1)
    (t : Tide (A := A) (fun i => (q i).site) k (f + max u v)) :
    let B := w.fee f x u ⊔ w.fee f y v
    (d.journal (A := A) (fun i => (q i).site) k).gain B
      (B ⊔ w.fee f (mid θ x y) (mid θ u v)) = 0 := by
  intro B
  have b := (w.gold hf hu (le_max_left u v) x).sup (w.gold hf hv (le_max_right ..) y)
  have m := w.gold hf
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv))
    (mid_max u v ht) (mid θ x y)
  let site : ∀ i, d.r.poses A i → s.Pair := fun i => (q i).site
  let cap := d.r.capsule (fun i => (d.q i).vox) (H.gears S.chassis) ⊤ A
  let post := d.poster site t.valid B
  have cover := (t.prints b).forms.covers
  have test {x u} (le : w.fee f x u ≤ B) : Tested cap t.valid d.v post (curtain w q x) (f + u) := by
    intro z hz
    apply (cover z hz.1).down
    refine ge_of_tendsto (b.tendsto site z) (mem_of_superset hz.2 ?_)
    intro i hi
    apply le_trans _ (le _)
    exact ((w.fee_site _ _ _ _ _).trans (congrArg (· + u) (ite_eq_left hi))).ge
  apply t.gain_sup_zero b m
  intro z hz
  by_cases seen : z ∈ d.U.sees (curtain w q (mid θ x y))
  · have gales := cyc d.U (fun i => (d.q i).vox) (fun i => (d.member i).has)
      _ _ (legitimate t.sub) ⊤
    have paid := curtain_chord api gales hx hy ht
      (test le_sup_left) (test le_sup_right) z ⟨hz, seen⟩
    apply paid.down
    rw [show mid θ (f + u) (f + v) = f + mid θ u v by unfold mid; ring]
    exact le_of_tendsto' (m.tendsto site z) fun _ => (w.bounds hf _ _ _).2
  · apply (cover z hz).down
    apply le_of_tendsto_of_tendsto (m.tendsto site z) (b.tendsto site z)
    have out : z ∈ d.U.sees (curtain w q (mid θ x y))ᶜ := by
      rw [d.U.sees_compl]; exact seen
    refine mem_of_superset out fun i hi => ?_
    change w.fee _ _ _ ((q i.1).site i.2) ≤ _
    change ¬w.Hit (mid θ x y) ((q i.1).part i.2) at hi
    rw [w.fee_site, ite_eq_right hi, zero_add]
    exact (mid_max u v ht).trans (max_le_max
      (w.bounds hf _ u _).1 (w.bounds hf _ v _).1)

end

open Supply PIT

variable {t : Terrain l Y} {I : Type} {M : Machine I} {q : Lamps M} {h : Holders q}
  {b : Books h.gears} {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {z : Booklet h b s.Pair}

public theorem planeLaw (bas : Bases H l)
    (g : P.Display r D z) (balanced : s.Balanced) (sane : s.Sane) :
    PlaneLaw r D z := by
  intro side a Z t f pos hf x y u v θ hx hy hu hv ht k A
  let w : Window s := ⟨balanced, sane, side, a, Z, t, pos⟩
  have cheap : 0 ≤ f + max u v := add_nonneg hf (le_max_of_le_left hu)
  filter_upwards [tide bas g.prints g.ready cheap] with i hi α hα
  obtain ⟨o, e, high⟩ := hi α hα
  rw [g.prints.reg_day o hα]
  exact charge (A := α) (k := o.train) api cyc w (fun _ => seats g.stays e sane.diff)
    hf hx hy hu hv ht high

end

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
