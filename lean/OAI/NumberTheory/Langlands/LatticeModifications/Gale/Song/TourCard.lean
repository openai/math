module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Ride.TourDrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPost

/-!
# Song cards

Cards package pointwise canopy data for one song. They come in
plain, canonical and accented forms. Each will be realized by one ride.
We also extract a song method from such a family of rides (a Season).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Real
variable {p : Nat.Primes} {n : ℕ} {E D : Type} {W : World} {X : Sheet p}
  {b r : ℝ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p} {s : Song l}

namespace Song

open AlgebraicGeometry.Langlands

abbrev arr (s : Song l) := s.q.arr s.side
abbrev profile (s : Song l) := s.q.profile s.side

structure Card (s : Song l) where
  site : s.Site
  panel (i : s.profile.Panel) : Mer p (s.profile.size i) (s.profile.Factors i)
  tails : Tails p S.n S.Emb
  dest : Lat p S.n S.Emb

namespace Card

variable (x : Card s)

def face (i : s.profile.Panel) : Post p (s.profile.size i) (s.profile.Factors i) where
  step := s.profile.step i
  tag := s.q.tag (s.arr.panelEquiv i)
  src := x.site.string.prev i
  dst := x.site.string.post i
  mer := x.panel i

def volt (i : S.clock.Panel) := (x.face (s.arr.panelEquiv.symm i)).volt

structure Legal (W : World) : Prop where
  face (i) : (x.face i).Good W.P
  tails : x.tails.Legal W
  dest : Post.Trail (x.site.string.lat (Fin.last _)) (x.tails.spur ++ x.tails.app) x.dest

structure Bare : Prop where
  face (i) : (x.face i).Good 0
  tails : x.tails = Tails.blank

structure Link (W : World) (r : ℝ) (x y : Card s) : Prop where
  site : x.site = y.site
  face (i) : Post.Link r (x.face i) (y.face i)
  tails : Tails.Link W r x.tails y.tails

structure Lit (X : Sheet p) (x : X.Pt → Card s) : Prop where
  label (z w) : (x z).site.label = (x w).site.label
  face (i) : Post.Lit X fun z => (x z).face i
  tails : Tails.Lit X fun z => (x z).tails
  dest : Gleam X fun z => (x z).dest

lemma Bare.volt {x : Card s} (h : x.Bare) : x.volt = 0 :=
  funext fun _ => (h.face _).zero

def raw (x : s.Site) : Card s where
  site := x
  panel i := Classical.choose (Post.exists_good_zero (x.string.modifies i))
  tails := .blank
  dest := x.string.lat (Fin.last _)

lemma raw_bare (x : s.Site) : (raw x).Bare :=
  ⟨fun i => Classical.choose_spec (Post.exists_good_zero (x.string.modifies i)), rfl⟩

lemma raw_legal (h : W.Ok) (x : s.Site) : (raw x).Legal W :=
  ⟨fun i => ((raw_bare _).face i).mono h.P.1, Tails.blank_legal h.P.1, .nil _⟩

lemma Legal.link {x : Card s} (h : x.Legal W) :
    Link W W.P (raw x.site) x :=
  ⟨rfl, fun i => Post.Good.link ((raw_bare _).face i) (h.face i),
    ⟨.inl ⟨rfl, rfl⟩, rfl, h.tails.cost.2⟩⟩

end Card

def card (x : D → s.Site) (c : Canopy fun d => (x d).string) (d : D) : Card s where
  site := x d
  panel i := c.panel i d
  tails := ⟨posts c.spur d, [], 0⟩
  dest := c.port d

variable {x : D → s.Site} {c : Canopy fun d => (x d).string}

lemma legal_card (hw : W.Ok) (hc : c.Good W.P W.N) (d : D) :
    (card x c d).Legal W where
  face i := (hc.face i).post d
  tails :=
    ⟨posts_good hc.spur d, by simp [card],
      (posts_length _ _).trans_le hc.bound, Nat.zero_le _, le_rfl, hw.P.1⟩
  dest := (hc.walk.trail d).append (.nil _)

lemma accent_cards (hr : r ∈ Set.Icc 0 W.P)
    (hc : c.Good W.P W.N) {f ξ} (ha : c.Accent X W.P r W.N f ξ)
    (hl : ∀ z w, (x (f z)).label = (x (f w)).label) :
    ∃ y : X.Pt → Card s, Card.Lit X y ∧
      ∀ z, (y z).Legal W ∧ Card.Link W r (card x c (f z)) (y z) ∧
        (y z).volt - c.volt (f z) = ξ z := by
  choose panel hp using fun i => (ha.face i).post (hc.face i)
  obtain ⟨k, hk, hs⟩ := posts_trace fun a h => ⟨hc.spur a h, ha.spur a h⟩
  obtain ⟨l, v, hl', hv, ht⟩ := ha.arrival.posts
  refine ⟨fun z => ⟨x (f z), fun i => panel i z, ⟨k z, l z, r⟩, v z⟩,
    ⟨hl, fun i => (hp i).1, ⟨hk, hl', fun _ _ => rfl⟩, hv⟩, fun z => ?_⟩
  obtain ⟨hlink, hgood⟩ := hs z
  obtain ⟨hn, ha, hd⟩ := ht z
  have hklen := (hlink.length_eq.symm.trans (posts_length _ _)).trans_le hc.bound
  refine ⟨⟨fun i => ((hp i).2 z).1, ⟨hgood, ha, hklen, hn, hr⟩,
      (Post.Trail.swap hlink (hc.walk.trail _)).append hd⟩,
    ⟨rfl, fun i => ((hp i).2 z).2.1, ⟨.inr hlink, rfl, le_rfl⟩⟩, ?_⟩

  ext i
  exact (((hp (s.arr.panelEquiv.symm i)).2 z).2.2).trans
    (congrArg _ (s.arr.panelEquiv.apply_symm_apply i))

open scoped Berk

structure Season (s : Song l) (W : World) where
  gear : Gear
  cal : Cal p s.Axis W s.slice gear
  ride : Card s → Ride p s.Axis
  sane (x : s.Site) : (s.path x).Sane
  valid {x : Card s} : x.Legal W → (ride x).Valid (s.path x.site) gear
  plain {x : Card s} : x.Legal W → x.Bare → (ride x).Plain
  flat {x y : Card s} : x.Legal W → y.Legal W → (ride x).base = (ride y).base
  compare {r : ℝ} : r ∈ Set.Icc 0 W.P → ∀ {x y : Card s}, x.Legal W → y.Legal W → Card.Link W r x y →
    Ride.Link gear (W.t r) (ride x) (ride y) ∧
    |(ride y).score - (ride x).score - s.price (y.volt - x.volt)| ≤
      exp (-s.slice.shift) * (W.err * r) / 2
  lit {X : Sheet p} {x : X.Pt → Card s} : Card.Lit X x → (∀ z, (x z).Legal W) →
    Ride.Ringing X (ride ∘ x) ∧
    ∀ a : Berk X.A, ∃ Λ, ∀ᶠ z in a.cn (K p), (s.path (x z).site).Λ = Λ

namespace Season
open Card Grid Digit Fr
variable (Y : Season s W)

open Classical in
def base :=
  if h : ∃ x : Card s, x.Legal W then (Y.ride h.choose).base else 0

lemma base_eq {x : Card s} (hx : x.Legal W) : Y.base = (Y.ride x).base := by
  have h : ∃ x : Card s, x.Legal W := ⟨x, hx⟩
  rw [base, dite_eq_left h]
  exact Y.flat h.choose_spec hx

def seat (x : Card s) (n) := (Y.ride x).seat W s.slice n

variable [ClaspAPI p.val]

lemma slide (hr : r ∈ Set.Icc 0 W.P) {x y : Card s}
    (hx : x.Legal W) (hy : y.Legal W) (h : Link W r x y) (hb : s.Accept W x.site) :
    ∀ᶠ n in atTop, Slide W s.slice Y.base (s.path x.site) r (s.price (y.volt - x.volt))
      (Y.seat x n) (Y.seat y n) := by
  rw [Y.base_eq hx]
  obtain ⟨hl, hp⟩ := Y.compare hr hx hy h
  exact hl.slide Y.cal (Y.sane _) hb (Y.valid hx) (by rw [h.site]; exact Y.valid hy) hr hp

variable [ShapeAPI p.val] [ShellAPI]

lemma drifts {x} (hl : Card.Lit X x) (hx : ∀ z, (x z).Legal W)
    (hb : ∀ z, s.Accept W (x z).site) :
    Drift X (fun z => s.path (x z).site) (fun n z => Y.seat (x z) n) ∧
    ∀ᶠ n in atTop, ∀ z, Good W s.slice Y.base (s.path (x z).site) (Y.seat (x z) n) := by
  obtain ⟨hr, hp⟩ := Y.lit hl hx
  have hv := fun z => Y.valid (hx z)
  have hs := fun z => Y.sane (x z).site
  refine ⟨hr.drift Y.cal hv hs hb hp, ?_⟩
  filter_upwards [hr.setUp Y.cal hv hs hb] with n h z
  rw [Y.base_eq (hx z)]
  exact (h z).good (hv z).live

def method : s.Method W where
  base := Y.base
  plain n x := Y.seat (raw x) n
  canopy x c n d := Y.seat (card x c d) n
  plain_good x hb := by
    have h := raw_legal Y.cal.ok x
    rw [Y.base_eq h]
    exact (Y.plain h (raw_bare _)).good Y.cal (Y.sane _) hb (Y.valid h)
  canopy_slide hc d hb := by
    have h := legal_card Y.cal.ok hc d
    have t := Y.slide ⟨Y.cal.ok.P.1, le_rfl⟩ (raw_legal Y.cal.ok _) h h.link hb
    rwa [(raw_bare _).volt, sub_zero] at t
  trace {D x c} hc {r} hr X {f ξ} ha hb hl := by
    obtain ⟨y, hl, h⟩ := accent_cards (x := x) hr hc ha hl
    have e (z) : (y z).site = x (f z) := (h z).2.1.site.symm
    obtain ⟨hd, hg⟩ := Y.drifts hl (fun z => (h z).1) (fun z => by rw [e]; exact hb z)
    simp_rw [e] at hd hg
    refine ⟨_, hd, hg, fun z => ?_⟩
    rw [← (h z).2.2]
    have hvol : (card x c (f z)).volt = c.volt (f z) := rfl
    have hsite : (card x c (f z)).site = x (f z) := rfl
    have t := Y.slide hr (legal_card (x := x) Y.cal.ok hc (f z)) (h z).1 (h z).2.1 (hb z)
    rwa [hsite, hvol] at t

end Season
end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
