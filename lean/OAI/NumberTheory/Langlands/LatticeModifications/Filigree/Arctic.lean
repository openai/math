module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SoundLevel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Echo.Same
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain

/-!
Camps for shine transfer, at the exact peak (false side).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall Gale FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit} [MatchAPI]

abbrev Room (g : Rise l Unit) := (stage g).Strings

private abbrev window (g : Rise l Unit) :
    Viewlet l (fun _ => g.y ()) Unit :=
  ⟨fun _ => 0, g.base, fun _ => g.neutral () false⟩

private abbrev tent (g : Rise l Unit) : Venue l (fun _ => g.y ()) :=
  ⟨fun _ => beta g ()⟩

private lemma shelter (ord : g.Ordinary) {q : l.Quake} (pin : q = peak g)
    (x : Room g → q.Pair) (reads : ∀ d, (castPair pin (x d)).string false = d ())
    (s : Bool) :
    ∃ c : Canopy (fun d => (x d).string s), c.Good 0 0 ∧
      ∀ (X : Sheet p) (r : ℝ) (y : (stage g).Path X.A), y.Harbor r 0 →
        ∃ ξ, c.Accent X r r 0 y.strings ξ := by
  subst pin
  obtain ⟨c,h⟩ := Canopy.exists_plain (fun d => (x d).string false)
  obtain ⟨c',h',-,go⟩ := Echo.ordinary (ord ()) x false s h
  have view : (window g).Sees (tent g) (stage g) := .refl
  exact ⟨_,h',fun X r y hy => ⟨_,go (Canopy.Good.accent_path view (i := ()) h
    y.strings y hy (fun z => (reads _).symm))⟩⟩

omit [MatchAPI] in
open AlgebraicGeometry.Langlands.Berk in
private lemma gloss {X : Sheet p} (cv : IsCurve X.A)
    {r κ ε : ℝ} (u v : X.Pt → ℝ) (a : ℝ)
    (hv : ∀ z, |v z| ≤ κ * r)
    (play : X.AW (ε*r) (fun z => u z - v z)) :
    Sampling.AW (inner (K p) X.A) ((κ+ε)*r) (fun z => u z + a) := by
  obtain ⟨q,rise,gap⟩ := play
  refine ⟨fun z => q z + a, ?_, fun z => ?_⟩
  · have h := (rise cv).add ((harmOn_const _ (-a)).wpshOn fun x hx => (rise cv x hx).covered)
    simpa only [Pi.neg_def, neg_add] using h
  · rw [add_sub_add_right_eq_sub, add_mul, show u z - q z = v z + (u z - v z - q z) by ring]
    exact (abs_add_le ..).trans (add_le_add (hv z) (gap z))

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {N : ℕ} {w : Arrays S Z} {H P ε : ℝ} {M : Type} {a : Gem g M}

/-- Extraction of a flicker on a static camp at a pinned peak. -/
lemma flicker_of_forecast
    (ord : g.Ordinary) (pin : ∀ k : Z, v.quake k = peak g)
    (x : Room g → v.Pose Z)
    (reads : ∀ d k, (castPair (pin k) ((x d).pair k)).string false = d ())
    (labels : ∀ d d', (x d).label = (x d').label)
    (offsets : ∀ d d', (x d).offset = (x d').offset)
    (shelters : ∀ d, a.paradigm d → x d ∈ allowed)
    (prices : ∀ d, a.paradigm d → 0 ≤ rain (x d))
    (gale : Forecast v Z rain allowed w H P ε N) (b : 0 < P) :
    ∃ u, a.flicker (level w + ε) u ∧
      ∀ d, a.paradigm d → u d ∈ Set.Icc (rain (x d)) (rain (x d) + 2*(ε * H)) := by
  choose roof good run using fun k s => shelter ord (pin k)
    (fun d => (x d).pair k) (fun d => reads d k) s
  let c : Camp v Z := ⟨Room g, x, roof⟩
  have base : c.Good 0 0 := good
  have robust : c.Good P N := base.mono b.le (Nat.zero_le _)
  let u := fun d : Room g => gale.u c d + ε * H
  have estimate d (hd : a.paradigm d) :
      u d ∈ Set.Icc (rain (x d)) (rain (x d) + 2*(ε * H)) := by
    have h : |gale.u c d + cost w (c.volt d) - rain (x d)| ≤ ε * H :=
      gale.estimate robust (shelters d hd)
    have l := base.cost_le le_rfl w d
    dsimp only [u]
    constructor <;> linarith [(abs_le.mp h), abs_le.mp l]
  refine ⟨u, ⟨fun d hd => (prices _ hd).trans (estimate _ hd).1, P,b,?_⟩, estimate⟩
  intro r hr A _ _ _ _ _ _ cv path harbor all
  let X : Sheet p := ⟨A⟩
  choose ξ sound using fun k s => run k s X r path harbor
  have accent : c.Accent X P r N path.strings (fun z k s => ξ k s z) :=
    ⟨fun _ _ => labels .., fun _ _ => offsets ..,
      fun k s => (sound k s).mono hr.2 le_rfl (Nat.zero_le _)⟩
  exact gloss cv _ _ _ (accent.cost_le hr.1 w)
    (gale.arc robust X hr accent (fun z => shelters _ (all z)))

omit [MatchAPI] in
private lemma swing (ord : g.Ordinary) {q : l.Quake} (pin : q = peak g)
    (z : q.Pair) (d : Room g) :
    ∃ y : q.Pair, y.label = z.label ∧ (castPair pin y).string false = d () ∧
      ((castPair pin z).string false = d () → y = z) := by
  subst pin
  by_cases h : z.string false = d ()
  · exact ⟨z,rfl,h,fun _ => rfl⟩
  · obtain ⟨y,e⟩ := (ordinary_complete (q := peak g) (ord ()) false).2 ⟨d (),z.label⟩
    exact ⟨y, congrArg Site.label e, congrArg Site.string e, fun h' => (h h').elim⟩

omit [MatchAPI] in
lemma castPair_label {q r : l.Quake} (e : q = r) (x : q.Pair) :
    (castPair e x).label = x.label := by subst e; rfl

omit [MatchAPI] in
lemma castPair_tier {q r : l.Quake} (e : q = r) (x : q.Pair) (n) :
    x.Tier n ↔ (castPair e x).Tier n := by subst e; rfl

abbrev leaves (q : (peak g).Pair) : Room g := fun _ => q.string false

/-- Shine a finite family of spot lower bounds through a beam. -/
lemma Gem.Beam.weather {D τ B δ L : ℝ} {V : Set M}
    [Subsingleton (↥Z)] (k : Z) (pin : v.quake k = peak g) (z : v.Pose Z)
    (ord : g.Ordinary)
    (beam : a.Beam N (castPair pin (z.pair k)) D τ V B δ)
    (gale : Forecast v Z rain allowed w H P ε N) (b : 0 < P)
    (light : level w + ε ≤ B) (charge : L ∈ Set.Icc 0 B)
    (prices : ∀ x, 0 ≤ rain x)
    (lets : ∀ x : v.Pose Z, x.Tier N → x.offset = z.offset → x ∈ allowed)
    (wet : ∀ m ∈ V, ∀ x : v.Pose Z, x.Tier N → x.offset = z.offset →
      (x.pair k).label ∈ a.trace m → leaves (castPair pin (x.pair k)) ∈ a.ball m D →
      (L+δ)*D ≤ rain x) :
    L*τ ≤ rain z + 2*(ε * H) := by
  have pin' (j : Z) : v.quake j = peak g := by rw [Subsingleton.elim j k]; exact pin
  let line (x : v.Pose Z) := leaves (castPair pin (x.pair k))
  choose row label reads fix using fun d j => swing ord (pin' j) (z.pair j) d
  let x (d : Room g) : v.Pose Z := ⟨row d, z.offset⟩
  have back (d : Room g) : line (x d) = d := funext fun _ => reads d k
  have labels d : (x d).label = z.label := funext (label d)
  have same : x (line z) = z := by
    refine Venue.Pose.ext (funext fun j => fix (line z) j ?_) rfl
    obtain rfl : j = k := Subsingleton.elim ..
    rfl
  have tier d (hd : a.paradigm d) : (x d).Tier N := by
    intro j
    obtain rfl : j = k := Subsingleton.elim ..
    apply (castPair_tier pin _ _).mpr
    apply beam.bound
    · rw [castPair_label, castPair_label]; exact label ..
    · exact show a.paradigm (line (x d)) from (back d).symm ▸ hd
  obtain ⟨u,h,warm⟩ := flicker_of_forecast ord pin' x reads
    (fun d d' => (labels d).trans (labels d').symm) (fun _ _ => rfl)
    (fun d hd => lets _ (tier d hd) rfl) (fun d _ => prices _) gale b
  have upper := (warm (line z) beam.paradigm).2
  rw [same] at upper
  refine le_trans (beam.shines light charge h ?_) upper
  intro m hm cover d near hd
  rw [castPair_label] at cover
  exact le_trans (wet m hm _ (tier d hd) rfl
    (by rwa [show ((x d).pair k).label = _ from label d k])
    (show line (x d) ∈ _ from (back d).symm ▸ near)) (warm d hd).1

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
