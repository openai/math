module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple.Joint
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Leaflet
import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet

/-!
# Camp guide criterion

Ordinary-word transfers by rallies. This works with auxiliaries:
Maple's mirror preserves auxiliary stave, so we can couple even
when a lobby's speaker choice varies with that stave.

* Stems in a compact menu, realizable by CM playback, yield token
  offers, via player price guarantees.
* A palette transfer (shares) lets one choose the menu to test
  **simultaneously** with another camp.
* Thus given a forcing theorem by such menus, get rallies.
* And we can also price offers in lists in preparation for the remote
  greedy argument (`Leaflet`).
* This suffices for prosperity and transfers.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Camp

open _root_.Filter Supply Tori FieldSetup Tender Mission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I J : Type} {U : UFrame I} {f g : Face}
  {A : Badges} {z : I → Badge → ℕ}

private lemma rated (h : Rate U f A z) : A.Nonempty :=
  Finset.image_nonempty.mp (Finset.card_pos.mp (h.single.symm ▸ Nat.one_pos))

private lemma ci (h : Rate U f A z) : U.CI :=
  ⟨_,h.flight.serial (rated h)⟩

variable {X Y : I → WireSys B.N} [GenericKit.{0}] [VelocityKit.{0}]
  {p : Camp S X J} {q : Camp S Y J}
  {ban : Finset Nat.Primes} {M : S.Maple J} {t : Tuner}
  {L : ∀ i, Cafe.Lobby S B (X i) g t} {L' : ∀ i, Cafe.Lobby S B (Y i) g t}

lemma Fair.valuable (hp : p.Fair U f) (inc : p.o.Income p.l)
    (rate : Rate U f A z) :
    p.run.Valuable U p.limit z A := by
  have on : Terrain.On (p.run.during U) f A (p.run.zoom z) :=
    ⟨rate.face, rate.flight.reindex (p.run.down U)⟩
  have live := hp.works.live hp.climate rate.toOn
  exact ⟨live,(inc hp.climate hp.fits on (rated rate)).paid rate.single,
    live.valid.strict.harvest_pos⟩

/-- The actual sample at this stem. -/
noncomputable def rootAt (p : Camp S X J) (w : Sigils) (s : S.Stem) (i : I)
    (j : (p.run i).I) : p.o.Cuts S w :=
  p.o.vox.rect ((p.run i).terrain j) w
    (p.rig.nest.cm p.ready ((p.run i).terrain j).venue w.forget.slots s)

noncomputable def root (p : Camp S X J) (w : I → Sigils) (s : I → S.Stem) :
    p.run.Actual w :=
  fun j => p.rootAt (w j.1) (s j.1) j.1 j.2

def Sells (p : Camp S X J) (ban : Finset Nat.Primes) (M : S.Maple J)
    (w : Sigils) (K : Set S.Dot) (i : I) (s : S.Stem) (h : S.Ink) : Prop :=
  S.Writable ban h ∧ p.rig.label M i h = s.d ∧ s.d ∈ K ∧ w.Admissible S s.offset

/-- Sell tokens on a compact tier (`K`); get actual samples and individual estimates
through lag. This uniform version of the timing trick of `Speaker.rises` pays for
both tierwise rallies and list estimates. -/
lemma market (he : Cafe.Hears p U ban M L) (hp : p.Fair U f)
    (rate : Rate U f A z) (sub : f ⊆ g)
    {K} (c : IsCompact K) :
    ∃ m, ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ s h, p.Sells ban M (lot A z i) K i s h →
      ∀ᶠ j in (p.run i).U.f,
        p.rootAt (lot A z i) s i j ∈ Terrain.rects p.o ((p.run i).terrain j) (lot A z i) m ∧
        rdist ((p.run i).lift ((L i h s.aux).token (lot A z i) s.offset) j)
          (p.rootAt (lot A z i) s i j) ≤ ε * (lot A z i).mass := by
  obtain ⟨D,he⟩ := he
  obtain ⟨m,b⟩ := p.rig.nest.cm_tier p.ready c
  refine ⟨m, fun ε e => ?_⟩
  have audible :=
    eventually_all.mpr fun amp : Speaker.Amplifies p.o p.l (fun _ => p.rig.nest.shape) =>
      amp (hp.works.live hp.climate rate.toOn).valid m D _ (half_pos e)
  filter_upwards [U.eventually_bind.mp audible, he] with i a works s h sale
  have plays := works h sale.1 s.aux
  rw [sale.2.1] at plays
  filter_upwards [a, plays.price ε e A (rate.face.trans sub) (z i) s.offset] with j hear price
  let t := (p.run i).terrain j
  let P Z := p.rig.nest.cm p.ready t.venue Z s
  have ok Z : t.Allows (lot A z i) m (P Z) := ⟨b _ _ _ sale.2.2.1, sale.2.2.2⟩
  refine ⟨⟨_,ok _,rfl⟩, ?_⟩
  have slots : (lot A z i).forget.slots ⊆ g.slots := by
    rw [lot,Badges.forget_withZoom]
    exact rate.toOn.slots.trans (Finset.image_subset_image sub)
  have eq : p.rootAt (lot A z i) s i j = p.o.vox.rect t (lot A z i) (P g.slots) :=
    Terrain.rect_restrict _ p.o.vox _ (P g.slots) slots
      (fun i hi => Finset.mem_image_of_mem Badge.slot (Finset.mem_image_of_mem Prod.fst hi))
  rw [eq]
  exact price (hear plays.amp (P g.slots) (ok _))

lemma rises_root (he : Cafe.Hears p U ban M L) (hp : p.Fair U f)
    (rate : Rate U f A z) (sub : f ⊆ g)
    (s : I → S.Stem) (h : I → S.Ink) {K} (c : IsCompact K)
    (hs : ∀ᶠ i in U.f, p.Sells ban M (lot A z i) K i (s i) (h i)) :
    p.run.Rises U (p.root (lot A z) s)
      (fun i => (L i (h i) (s i).aux).token _ (s i).offset) := by
  let d : Bid S X (lot A z) := fun i => (L i (h i) (s i).aux).token _ (s i).offset
  obtain ⟨m,a⟩ := market he hp rate sub c
  have b ε (e : 0 < ε) : ∀ᶠ j in (p.run.during U).f,
      p.root (lot A z) s j ∈ Terrain.rects p.o (p.run.site j) (lot A z j.1) m ∧
      rdist (p.run.lifted d j) (p.root (lot A z) s j) ≤ ε * (lot A z j.1).mass := by
    apply U.eventually_bind.mpr
    filter_upwards [a ε e, hs] with i hi hj using hi (s i) (h i) hj
  refine Run.rises (hp.works.takes d) ?_ ?_ m ((b 1 one_pos).mono fun _ => And.left)
  · exact fun ε e => (b ε e).mono fun _ h =>
      (gap_le_rdist ..).trans ((rdist_comm ..).le.trans h.2)
  · exact fun ε e => (b ε e).mono fun _ h => (gap_le_rdist ..).trans h.2

/-- Stem forcing hypothesis for ordinary pitch. -/
def Forced (p : Camp S X J) (U : UFrame I) (f : Face) : Prop :=
  ∀ {A z}, Rate U f A z →
    ∀ P, p.l.Ambit U.f P →
      ∀ a,
        (∀ (K N) (_ : IsCompact K) (_ : IsCompact N) (s : I → S.Stem),
          (∀ᶠ i in U.f, (s i).d ∈ K ∧ (lot A z i).Admissible S (s i).offset ∧ P N i (s i).d) →
          p.run.Leans U (p.root (lot A z) s) a) →
        p.run.Holds U a

/-- Leaflets for the right campaign offered on compact ranges of both palettes.
The left label is also bounded — so with the same ink, stave and offsets we'd have
a sale on the left, too. -/
def tray (p : Camp S X J) (q : Camp S Y J) (ban : Finset Nat.Primes) (M : S.Maple J)
    (L : ∀ i, Cafe.Lobby S B (Y i) g t) (w : I → Sigils) :
    q.run.Tray w :=
  fun i n d a => ∃ s h, q.Sells ban M (w i) (S.levels n) i s h ∧
    p.rig.label M i h ∈ S.levels n ∧ (L i h s.aux).token (w i) s.offset = d ∧
    q.rootAt (w i) s i = a

lemma rallies (hp : p.Fair U f) (hq : q.Fair U f) (k : q.Forced U f)
    (share : M.Shares ban U.f p.rig q.rig)
    (left : Cafe.Hears p U ban M L) (right : Cafe.Hears q U ban M L')
    (rate : Rate U f A z) (sub : f ⊆ g) {oks : Bid S Y (lot A z) → Prop}
    (hook : ∀ (h : I → S.Ink) (d : I → _) (off : I → _),
      p.run.Offered U (w := lot A z) (fun i => (L i (h i) (d i)).token _ (off i)) →
      oks (fun i => (L' i (h i) (d i)).token (lot A z i) (off i))) :
    q.run.Rallies U (lot A z)
      (fun d => oks d ∧ Run.Stays U (tray p q ban M L' (lot A z)) d) := by
  apply hq.works.rallies
  intro a ha
  apply k rate _ share.ambit a
  intro K N c d s hs
  have menu : ∀ᶠ i in U.f, M.menu ban p.rig q.rig N i (s i).d :=
    hs.mono fun _ hi => hi.2.2
  obtain ⟨w,h,e,ed,l,b⟩ := Maple.mirror N s menu
  have sale : ∀ᶠ i in U.f, q.Sells ban M (lot A z i) K i (s i) (h i) := by
    filter_upwards [hs,b] with i x y using ⟨y.1,y.2.2,x.1,x.2.1⟩
  refine ha _ _ (rises_root right hq rate sub s h c sale) ⟨hook _ _ _ ?_, ?_⟩
  · simp_rw [← e,← ed]
    refine (rises_root left hp rate sub w h d ?_).offered
    filter_upwards [hs,b] with i x y
    exact ⟨y.1,l i,y.2.1,(e i).symm ▸ x.2.1⟩
  · obtain ⟨n,m⟩ := S.levels.exists_superset_of_isCompact (c.union d)
    refine ⟨n, ?_⟩
    filter_upwards [sale,b] with i x y
    refine ⟨_,s i,h i,⟨x.1,x.2.1,m (.inl x.2.2.1),x.2.2.2⟩,?_,rfl,rfl⟩
    rw [l]
    exact m (.inr y.2.1)

lemma joint {good : ∀ o : Outpost B, S.Scope o.p → Prop} {q : Camp S X J}
    (hp : Cafe.Pitch good p U f ban M L)
    (hq : Cafe.Pitch good q U f ban M L)
    (k : q.Forced U f)
    (share : M.Shares ban U.f p.rig q.rig)
    (rate : Rate U f A z) :
    q.run.Rallies U (lot A z) (p.run.Offered U) ∧
      q.run.Leaflets U (tray p q ban M L (lot A z)) := by
  have r := rallies hp.toFair hq.toFair k share hp.hears hq.hears rate hp.sub
    (oks := p.run.Offered U) (fun _ _ _ => id)
  refine ⟨r.mono (fun _ => And.left), ⟨?_, ?_, r.mono (fun _ => And.right)⟩⟩
  · rintro i n m e d ⟨a,s,h,⟨x,y,j,k⟩,u,v⟩
    exact ⟨a,s,h,⟨x,y,S.levels.subset e j,k⟩,S.levels.subset e u,v⟩
  · intro n
    obtain ⟨m,b⟩ := market hq.hears hq.toFair rate hq.sub (S.levels.isCompact n)
    refine ⟨m, fun ε e => (b ε e).mono ?_⟩
    rintro i price d t ⟨s,h,a,-,rfl,rfl⟩
    exact (price s h a).mono fun _ g => ⟨g.1,(gap_le_rdist ..).trans g.2⟩

theorem cafeGuide (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (inc : ∀ o l, good o l → o.Income l)
    (forcing : ∀ {I J : Type} {X : I → WireSys B.N} {p : Camp S X J} {U f},
      good p.o p.l → p.Polar U f → p.Forced U f) :
    Cafe.Guide S B good where
  fills hp _ _ rate := by
    have := ci rate
    have v := hp.toFair.valuable (inc _ _ hp.welcome) rate
    obtain ⟨x,w⟩ := v.prospers (joint hp hp (forcing hp.welcome hp.toPolar) hp.self rate).2
    exact ⟨x,(v.toLive.pass_iff _).mpr w⟩
  transfers hp hq fwd rev _ _ rate _ hx := by
    have := ci rate
    have v := hp.toFair.valuable (inc _ _ hp.welcome) rate
    have t := hq.toFair.valuable (inc _ _ hq.welcome) rate
    obtain ⟨r,s⟩ := joint hp hq (forcing hq.welcome hq.toPolar) fwd rate
    exact (t.toLive.pass_iff _).mpr
      (v.transfer t (t.prospers s)
        (joint hq hp (forcing hp.welcome hp.toPolar) rev rate).1
        r ((v.toLive.pass_iff _).mp hx))

  ties := by
    intro I J X Y p q U f ban M g t L L' μ sub _ go hp hq e e' fires share c _ _ rate x w
    have v := hp.works.live hp.climate rate.toOn
    have v' := hq.works.live hq.climate rate.toOn
    apply (v'.pass_iff _).mpr
    refine v.tie v' μ (fun _ i => c _ (rate.face i)) ?_ ((v.pass_iff _).mp w)
    refine (rallies hp hq.toFair (forcing go hq) share e e' rate sub
      (oks := p.run.Arises U μ) ?_).mono (fun _ => And.left)
    intro h d off offered
    exact ⟨_,offered,fires.mono fun _ hi => hi _ _ _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Camp
