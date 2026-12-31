module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Snap
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Compact plaque and fixed center anchors

Interpretation of tiers on arrays, `force:env`.

We can use tier samples rather than referring to finite unions
of anchors: in fixed-tier asymptotics, every such sample can be realized over one of finitely
many compact plaques, through a fixed positive depth with one
of finitely many fixed centers. And every finite family of such
anchors fits some tier.

Finite unions allowed (can even enlarge to product form).
One common positive depth suffices (can always weaken depths).
Slots, choices of side (`Bank`), varying tags and levels as for
the pressure statements.

In the pressure limits, `Reframe` only changes the display of the offer, not any of the
measured lengths; see separate price and rectangle lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open FieldSetup MGL Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (a : Badges)

/-- Describes a product of finite unions of boxes, anchored on the specified side(s).
We even let the label condition be an arbitrary compact set of representatives here
(e.g. not necessarily on plaques). -/
structure Anchors where
  labels : Set (AutoSpace S.n F)
  compact : IsCompact labels
  depth : ℝ
  positive : 0 < depth
  centers (z : a.slots) (s : Bool) : Finset ((r.v0.quake z).String s)

namespace Anchors
variable {r a}

structure Has (c : Anchors r a) (b : Bank) {i : I} (u : r.poses a i) : Prop where
  inside : u.Inside r.x (r.micro i) a
  labels : ∀ z, (u.pair z).label ∈ c.labels
  centered : ∀ z : a.slots, b.sideCount z fun s =>
    ∃ t ∈ c.centers z s, Tags.String.Synch c.depth ((u.pair z).string s) t

private lemma pass {b : Bank} {z} {p q : Bool → Prop} (h : b.sideCount z p)
    (f : ∀ s, p s → q s) : b.sideCount z q := by
  cases b with
  | facing => exact f _ h
  | joint => exact h.imp f
  | double => exact fun s => f s (h s)

private lemma pick {b : Bank} {z} {p : Bool → Prop} (h : b.sideCount z p) :
    ∃ s, p s := by
  cases b with
  | facing => exact ⟨_,h⟩
  | joint => exact h
  | double => exact ⟨false,h false⟩

private lemma same_bound {q : l.Quake} (x : q.Pair) {n : ℤ} (s t) :
    (x.string s).Bounded n ↔ (x.string t).Bounded n := by
  have e := x.compat.2 0 0 (by simp)
  erw [Tags.String.bounded_iff_zero, Tags.String.bounded_iff_zero]
  cases s <;> cases t <;> first | rfl | rw [e]

lemma fits (c : Anchors r a) :
    ∀ᶠ n in atTop, ∀ (b : Bank) (i : I) (u : r.poses a i),
      c.Has b u → (⟨i,u⟩ ∈ b.tier r a n) := by
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact c.compact
  have := Scope.tilt_separable p
  have hd : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)⁻¹ ≤ c.depth := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds c.positive)
  have : ∀ᶠ n : ℕ in atTop, ∀ z s (t : c.centers z s),
      t.val.Anchored c.depth n ∧ t.val.Bounded n := by
    simp only [eventually_all]
    intro z s t
    obtain ⟨k,hk⟩ := t.val.exists_bounded
    exact (t.val.often_anchor c.depth).and ((eventually_ge_atTop k.toNat).mono
      fun _ le => hk.weaken (by omega))
  filter_upwards [eventually_ge_atTop m, hd, this] with n le dep h b i u hu
  refine ⟨⟨fun z => ⟨S.levels.subset le (hm (hu.labels z)), fun s => ?_⟩, hu.inside⟩, ?_⟩
  · obtain ⟨s',t,ht,hs⟩ := pick (hu.centered z)
    exact (same_bound _ _ _).mp ((hs.bounded_iff c.positive).mpr (h z s' ⟨t,ht⟩).2)
  intro z
  refine pass (hu.centered z) ?_
  rintro s ⟨t,ht,hs⟩
  exact (hs.anchor_iff.mpr (h z s ⟨_,ht⟩).1).mono dep le_rfl

theorem realize (post : Postcards l) (q : Filter I)
    (lim : ∀ U : UFrame I, U.f ≤ q → Venue.Limit U a.slots r.v r.v0)
    (leg : ∀ z ∈ a.slots, (r.v0.quake z).Legal)
    (n : ℕ) :
    ∃ (x : Album l) (c : Anchors r a), c.labels = x.pictures ∧
      ∀ᶠ i in q, ∀ (b : Bank) (u : r.poses a i), ⟨i,u⟩ ∈ b.tier r a n →
        ∃ v, Reframe u v ∧ c.Has b v := by
  obtain ⟨x,m,cm,pic⟩ := post n
  let d := ((m:ℝ)+1)⁻¹
  choose ctr _ net using fun (z : a.slots) s =>
    Tags.String.anchor_net (id : (r.v0.quake z).String s → _) d m
  refine ⟨x,⟨_,cm,d,by unfold d; positivity,ctr⟩,rfl,?_⟩
  refine mem_iff_ultrafilter.mpr fun uf hu => ?_
  refine (Campaign.image_limit (lim ⟨uf⟩ hu) leg d).mono ?_
  intro i hi b u mem
  obtain ⟨v,hv,pv,t⟩ := pic b r a i u mem
  obtain ⟨y,h⟩ := hi v
  refine ⟨v,hv,t.1.inside,pv,fun z => pass (t.2 z) fun s hs => ?_⟩
  obtain ⟨w,hw,e⟩ := net z s _ ((h z s).anchor_iff.mpr hs)
  exact ⟨w,hw,(h z s).symm.trans e⟩

end Anchors

/-- The initial vertex test (included in `Synch`) costs nothing for a
positive-depth box testing the last vertex. -/
lemma start_close {v v' : Venue l y} {z : ℕ} {s : Bool}
    {x : (v.quake z).String s} {x' : (v'.quake z).String s}
    {d : ℝ} (h : Coset.Close (Tags.depth p _ d) (x.lat (Fin.last _)) (x'.lat (Fin.last _))) :
    Coset.Close (Tags.depth p _ (p*d)) (x.lat 0) (x'.lat 0) := by
  rw [x.start, x'.start]
  let D := (v.quake z).tags s
  exact h.shiftMap _ _ _ D.frob_algebraMap (fun _ hx => Tags.frob_mem_depth.mpr hx)

/-- Compact pieces of this album lie inside open marked charts. -/
lemma Album.widen [HaveLocale] (x : Album l) {b} (h : b ∈ x.cards) :
    letI := l.action
    ∃ m : Jordan l.geometry.ν, IsOpen (m : Set (Offset S.n F)) ∧
      closure (b.mask : Set (Offset S.n F)) ⊆ m ∧
      (⟨b.base,m⟩ : l.geometry.Foot).Reads x.K :=
  letI := l.action
  l.geometry_OK.widen_reads x.level (x.reads _ h)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
