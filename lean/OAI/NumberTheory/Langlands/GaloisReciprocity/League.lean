module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Film
import OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog.CatalogMax

/-!
# League of venues with maximal common catalog ledger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open Filter Catalog
open scoped Topology
variable {L : ℝ} {f : Fixture L} {t : Terrain}
  {σ : Roster} {I : Type}


abbrev Venue.ledger (v : Venue f) (t : Terrain) := (v.catalog t).ledger

/-- A venue at which the ledger cannot be strictly extended, serving as
a baseline; top-ranked venues above that baseline are league members. -/
structure League (f : Fixture L) (t : Terrain) where
  studio : Studio f t
  peak : Venue f
  maximal : Peak (fun v => Venue.catalog v t) peak

def League.Member (s : League f t) (v : Venue f) : Prop :=
  s.peak.ledger t ≤ v.ledger t

/-- All hot films at v can achieve at least their Record at w. -/
def Replay (t : Terrain) (v w : Venue f) : Prop :=
  ∀ {σ} (x : Film v σ t), x.Hot →
    ∃ y : Film w σ t, y.Hot ∧ x.Record ⊆ y.Record

theorem Replay.le {v w : Venue f} (h : Replay t v w) :
    v.ledger t ≤ w.ledger t := by
  rintro _ _ ⟨x,hx,k⟩
  obtain ⟨y,hy,xy⟩ := h x hx
  exact ⟨y,hy,k.trans xy⟩

theorem Replay.member {s : League f t} {v w : Venue f} (h : Replay t v w)
    (hv : s.Member v) : s.Member w :=
  le_trans hv h.le

def KeepsLimit (t : Terrain) {I : Type} (U : UFrame I)
    (v : I → Venue f) (w : Venue f) : Prop :=
  ∀ {σ} (x : ∀ i, Film (v i) σ t),
    (∀ᶠ i in U.f, (x i).Hot) → FundedAlong U.f (fun i => (x i).Record) →
    ∃ y : Film w σ t, y.Hot ∧ {p | ∀ᶠ i in U.f, p ∈ (x i).Record} ⊆ y.Record ∧
      ∀ e B d, 0 < d →
        Tendsto (fun i => (x i).profile e B d) U.f (𝓝 (y.profile e B d))

lemma KeepsLimit.upper {U : UFrame I} {v : I → Venue f} {w} (h : KeepsLimit t U v w) :
    Upper U.f (fun i => (v i).catalog t) (w.catalog t) := by
  intro σ s hs S fund mem
  have inst (i) : Nonempty (Film (v i) σ t) := (Film.blank _ _ _).nonempty
  obtain ⟨x,hx⟩ : ∃ x : ∀ i, Film (v i) σ t,
    ∀ᶠ i in U.f, (x i).Hot ∧ s i ⊆ (x i).Record :=
    U.eventually_exists.mp hs
  have ex : S ⊆ {p | ∀ᶠ i in U.f, p ∈ (x i).Record} :=
    fun p hp => (hx.and (mem p hp)).mono (fun i hi => hi.1.2 hi.2)
  obtain ⟨y,hy,hyx,_⟩ := h x (hx.mono (fun _ => And.left))
    (fun a ε hε => (fund a ε hε).imp (fun _ hp => ex hp))
  exact ⟨y,hy,ex.trans hyx⟩

theorem Studio.complete (h : Studio f t) :
    Complete (fun v : Venue f => v.catalog t) where
  laws v := v.laws _
  upper U _ x := (h.limit U x).imp (fun _ => KeepsLimit.upper)

theorem Studio.league (h : Studio f t) (v : Venue f) :
    ∃ s : League f t, v.ledger t ≤ s.peak.ledger t := by
  obtain ⟨w,h1,h2⟩ := h.complete.exists_peak v
  exact ⟨⟨h,w,h2⟩, h1⟩

namespace League

variable (s : League f t)

lemma member_peak : s.Member s.peak := le_rfl

lemma member_le {v} (hv : s.Member v) : v.ledger t ≤ s.peak.ledger t :=
  s.maximal v hv

theorem limit (U : UFrame I) [U.CI] (v : I → Venue f)
    (hv : ∀ᶠ i in U.f, s.Member (v i)) :
    ∃ w, s.Member w ∧ KeepsLimit t U v w := by
  obtain ⟨w,hw⟩ := s.studio.limit U v
  exact ⟨w,Upper.keeps (w.laws t) (KeepsLimit.upper hw) (s.peak.laws t) hv,hw⟩

/-- Realize arbitrarily indexed families simultaneously by league venue,
provided every finite subsystem realized somewhere subordinate. -/
theorem realize {σ : I → Roster} (q : ∀ i, Set ((σ i).Check t))
    (fund : ∀ i, Roster.Funded (q i))
    (h : ∀ i u, u ⊆ q i → u.Finite →
      ∃ v : Venue f, v.ledger t ≤ s.peak.ledger t ∧ (v.catalog t).has u) :
    ∃ w, s.Member w ∧ ∀ i, (w.catalog t).has (q i) := by
  refine s.studio.complete.joint s.peak q fund ?_
  intro i u hu hf
  obtain ⟨v,hv,h⟩ := h i u hu hf
  exact transfer_finite (v.laws t) (s.peak.laws t) hv hf h

theorem jointly {σ : I → Roster} {v : I → Venue f}
    (x : ∀ i, Film (v i) (σ i) t) (hx : ∀ i, (x i).Hot)
    (hv : ∀ i, (v i).ledger t ≤ s.peak.ledger t) :
    ∃ w, s.Member w ∧ ∀ i, ∃ y : Film w (σ i) t, y.Hot ∧ (x i).Record ⊆ y.Record :=
  s.realize (fun i => (x i).Record) (fun i => (x i).funded (hx i))
    (fun i _ h _ => ⟨_,hv i,x i,hx i,h⟩)

theorem transfer {v : Venue f} (x : Film v σ t) (hx : x.Hot)
    (hv : v.ledger t ≤ s.peak.ledger t) :
    ∃ w, s.Member w ∧ ∃ y : Film w σ t, y.Hot ∧ x.Record ⊆ y.Record := by
  obtain ⟨w,h,m⟩ := s.jointly (fun _ : Unit => x) (fun _ => hx) (fun _ => hv)
  exact ⟨w,h,m ()⟩

end League

abbrev Shrinker := {k : ℝ // 0 < k}

/-- FilmScreen q seen at infinitesimal age-duration, at fixed band. -/
def Focus (p q : FilmScreen σ t L) : Prop :=
  ∃ l : Filter Shrinker, l.NeBot ∧
    Tendsto (fun k : Shrinker => (k : ℝ)) l (𝓝[>] 0) ∧
    ∀ e (B : t.Frame L) d, 0 < d →
      Tendsto (fun k : Shrinker => p e (Terrain.Frame.shrink B k k.property) (k * d))
        l (𝓝 (q e B d))

theorem Studio.focus (s : Studio f t) (v : Venue f) :
    ∃ w : Venue f, Replay t v w ∧
      ∀ {σ} (x : Film v σ t), x.Hot →
      ∃ y : Film w σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ Focus x.profile y.profile := by
  obtain ⟨U,hU,hu⟩ := Catalog.cofinal_frame ℕ
  let k : ℕ × ℕ → Shrinker := fun n => ⟨1 / (n.2 + 1 : ℝ), by positivity⟩
  have hk : Tendsto (fun i => (k i : ℝ)) U.f (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp hu, Eventually.of_forall fun i => (k i).property⟩
  choose vi hvi using fun i => s.shrink v (k i).property
  obtain ⟨w,h⟩ := s.limit U vi
  refine ⟨w, ?_⟩
  apply (show ∀ {p q : Prop}, (q → p) → q → p ∧ q from fun h a => ⟨h a,a⟩)
  · intro e σ x hx
    obtain ⟨y,hy,yx,_⟩ := e x hx
    exact ⟨y,hy,yx⟩
  intro σ x hx
  choose y hy xy he using fun i => hvi i x hx
  have hp : x.Record ⊆ {p | ∀ᶠ i in U.f, p ∈ (y i).Record} :=
    fun _ p => Eventually.of_forall fun i => xy i p
  obtain ⟨z,hz,zr,zp⟩ := h y (Eventually.of_forall hy)
    (fun a ε hε => (x.funded hx a ε hε).imp fun _ xa => hp xa)
  refine ⟨z,hz,hp.trans zr, U.f.map k, inferInstance, tendsto_map'_iff.mpr hk, ?_⟩
  intro e B d hd
  exact tendsto_map'_iff.mpr ((zp e B d hd).congr (fun i => he i e B d hd))

end OAI.NumberTheory.Langlands.GaloisReciprocity
