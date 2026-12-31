module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Cards for testing contact

A card names finitely many port requests and a rational grid of prices.
To play it, provide stalls (ports, with centers possibly varying along
the episode). For each request we require that the suitable stalls,
with centers achieving the requested accuracy, cover the footprint of
that request. Address origins of individual requests can be freely
chosen in prescribed open sets, once for each request before the episode.

`Mode` controls the targets. We specify in particular a clearance d
from residual, and optionally a toric stencil regime. Whenever tags
are within regime targets pass through the node. In toric regime
targets must be CM templates. Thus the return requirement for stalls
is about fixed templates at finite precision.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open MGL FieldSetup Tags.String

/-- A cradle with a chosen auxiliary frame for the reference. -/
structure Bower (l : S.Scope p) (a : S.QuakeShape) extends Cradle l a where
  base : Cradle.auxShape S

namespace Bower

abbrev of (n : l.Nest) (h : n.Ready) (A : Cradle.auxShape S) : Bower l n.shape :=
  ⟨Cradle.of n h,A⟩

variable (n : Bower l a)

abbrev nest : l.Nest := n.toCradle.nest
abbrev ref : l.RootDay a := n.cm n.base _

structure Supports (b : Banner l a) : Prop where
  root : b.root = n.ref
  spun : n.nest.Spun

end Bower

variable {b : Banner l a} {n : Bower l a} {Ω : Plaque S}
  {v : I → Venue l (fun _ => a)} {ι : Type}

/-- d positive with tags through d from residual; optionally a toric
configuration through fixed precision. -/
structure Mode (n : Bower l a) where
  d : ℝ
  pos : 0 < d
  light : Option (S.Timbre p)
  shines : ∀ z ∈ light, n.nest.Shines z

def Mode.OK (m : Mode n) (H : ℝ) (z : S.Timbre p) : Prop :=
  TagSynch m.d z (Cradle.residual _ _) ∧ ∀ z₀ ∈ m.light, TagSynch H z z₀

abbrev Target (l : S.Scope p) (a : S.QuakeShape) := (z : S.Timbre p) → Banner.Days l a z

/-- Target through node with fixed margin, required CM in toric mode. -/
structure Mode.Good (m : Mode n) (H δ : ℝ) (t : Target l a) : Prop where
  through {z} : m.OK H z → Synch δ n.ref (t z)
  toric : m.light ≠ none →
    ∃ B, t = n.cm B ∧ ∃ h > 0, Synch h n.ref (n.cm B (Cradle.residual _ _))

structure Banner.Stall (b : Banner l a) (v : I → Venue l (fun _ => a)) where
  port : Portico S
  c : b.Centers v

namespace Banner.Stall
variable (s : b.Stall v)

structure Valid (U : UFrame I) : Prop where
  reads : b.Reads s.port
  nears : b.Nears U s.c

def Reaches (U : UFrame I) (H : ℝ) (t : Target l a) : Prop :=
  ∀ᶠ i in U.f, ∃ y ∈ s.c i, Synch H (t ((v i).tag b.x)) y

abbrev plaint (q : Fare) : b.Plaint v := ⟨s.port,q,s.c⟩

end Banner.Stall

def Banner.Timed (b : Banner l a) (m : Mode n) (H : ℝ) (U : UFrame I)
    (v : I → Venue l (fun _ => a)) : Prop :=
  ∀ᶠ i in U.f, m.OK H ((v i).tag b.x)

lemma Mode.Good.nears {m : Mode n} {H δ t} (g : m.Good H δ t)
    (h : 0 < H) (d : 0 < δ) (eq : b.root = n.ref)
    {U : UFrame I} (ht : b.Timed m H U v)
    {s : b.Stall v} (near : s.Reaches U H t) : b.Nears U s.c := by
  refine ⟨_, lt_min d h, ?_⟩
  filter_upwards [ht,near] with i tim c
  obtain ⟨y,hy,r⟩ := c
  refine ⟨y,hy,?_⟩
  rw [eq]
  exact ((g.through tim).mono (min_le_left ..)).trans (r.mono (min_le_right ..))

def Banner.Thick (b : Banner l a) (d : AutoSpace S.n F) (V W : Plaque S) : Prop :=
  ∃ V' W' : Plaque S, b.Reads ⟨d,V',W'⟩ ∧
    closure (V : Set (Offset S.n F)) ⊆ interior (V' : Set (Offset S.n F)) ∧
    closure (W : Set (Offset S.n F)) ⊆ interior (W' : Set (Offset S.n F))

/-- A port (with leeway for origin) and target. -/
structure Request (b : Banner l a) (Ω : Plaque S) where
  origins : Set (AutoSpace S.n F)
  U : Plaque S
  V : Plaque S
  isOpen : IsOpen origins
  nonempty : origins.Nonempty
  reads : ∀ d ∈ origins, b.Reads ⟨d,U,V⟩
  thick : ∀ d ∈ origins, b.Thick d U V
  inside : ∀ d ∈ origins, Portico.Inside ⟨d,U,V⟩ Ω
  target : Target l a

abbrev Request.port (r : Request b Ω) (d : AutoSpace S.n F) : Portico S := ⟨d,r.U,r.V⟩

def Request.Served (r : Request b Ω) (U : UFrame I) (H : ℝ) (s : ι → b.Stall v) : Prop :=
  ∃ d ∈ r.origins, ∀ u ∈ r.U, ∀ w ∈ r.V, ∃ i, (s i).Reaches U H r.target ∧
    (s i).port.d = d ∧ u ∈ (s i).port.U ∧ w ∈ (s i).port.V

abbrev PriceGrid := Finset (ℚ × ℚ)
abbrev qfare (q : ℚ × ℚ) : Fare := (q.1,q.2)

structure Card (b : Banner l a) (m : Mode n) (Ω : Plaque S) where
  H : ℝ
  pos : 0 < H
  δ : ℝ
  margin : 0 < δ
  requests : Finset (Request b Ω)
  good : ∀ r ∈ requests, m.Good H δ r.target
  grid : PriceGrid
  fits : ∀ q ∈ grid, (qfare q).Fits b.j

namespace Card

variable {m : Mode n} (k : Card b m Ω)

abbrev Index (ι : Type) := ι × k.grid

abbrev plaint (s : ι → b.Stall v) (j : k.Index ι) :=
  (s j.1).plaint (qfare j.2)

structure Play (U : UFrame I) (s : ι → b.Stall v) : Prop where
  valid : ∀ i, (s i).Valid U
  inside : ∀ i, (s i).port.Inside Ω
  served : ∀ r ∈ k.requests, r.Served U k.H s

variable {k} {s : ι → b.Stall v} {U : UFrame I}

lemma Play.good (h : k.Play U s) (j : k.Index ι) : (k.plaint s j).Good U Ω where
  reads := (h.valid _).reads
  nears := (h.valid _).nears
  inside := h.inside _
  fits := k.fits _ j.2.2

variable (k)

/-- A basic way to play: one satisfactory stall per request. -/
lemma play (eq : b.root = n.ref) (tim : b.Timed m k.H U v)
    {s : k.requests → b.Stall v}
    (ports : ∀ i, ∃ d ∈ i.1.origins, (s i).port = i.1.port d)
    (centers : ∀ i, (s i).Reaches U k.H i.1.target) :
    k.Play U s where
  valid i := by
    constructor
    · obtain ⟨d,hd,eq⟩ := ports i
      rw [eq]
      exact i.1.reads _ hd
    · exact (k.good _ i.2).nears k.pos k.margin eq tim (centers i)
  inside i := by
    obtain ⟨d,hd,e⟩ := ports i
    rw [e]
    exact i.1.inside _ hd
  served r hr := by
    obtain ⟨d,hd,e⟩ := ports ⟨r,hr⟩
    refine ⟨d,hd,fun u hu w hw => ⟨⟨r,hr⟩, centers _, ?_⟩⟩
    rw [e]
    exact ⟨rfl,hu,hw⟩

def actual (v : I → Venue l (fun _ => a)) (i : k.requests) : b.Stall v where
  port := i.1.port i.1.nonempty.choose
  c _ := some (i.1.target _)

lemma play_actual (eq : b.root = n.ref) (tim : b.Timed m k.H U v) :
    k.Play U (k.actual v) :=
  k.play eq tim
    (fun i => ⟨_,i.1.nonempty.choose_spec,rfl⟩)
    (fun _ => Eventually.of_forall fun _ => ⟨_,rfl,Synch.refl _⟩)

end Card

open Set in
def Portico.Clear (l : S.Scope p) (K : Subgroup l.J) (port : Portico S) : Prop :=
  InjOn (l.view port.d) (closure (port.U : Set _) ×ˢ ((K : Set l.J) ×ˢ univ)) ∧
  InjOn (l.view port.d) (closure (port.V : Set _) ×ˢ ((K : Set l.J) ×ˢ univ))

/-- Additionally clear even through specified window subgroups. -/
def Card.Spacious {m : Mode n} (k : Card b m Ω) (G : Finset (Subgroup l.J)) :=
  ∀ r ∈ k.requests, ∀ K ∈ G, ∀ d ∈ r.origins, Portico.Clear l K (r.port d)

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
