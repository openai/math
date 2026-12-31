module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.TourCard
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourDirect
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog

/-!
# Static course for a song

For each slab, a program walking from that reading to terminals,
with analytic edge data provided by the cards during motions.
Code and load certify all sweeps, up to growth (needed to make
spacing and triangle errors fit).

Fuel here before the slit-dependent rescaling (code on a slab).

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {G B : Fuel} {σ : Type} {r : ℝ}

namespace Song

open AlgebraicGeometry.Langlands

variable (s : Song l)

abbrev Index := s.q.shape.Horizon s.side s.b
abbrev slab (w : s.Index) := s.q.shape.slab p s.side s.d.color w
abbrev Ready := Cursor.Ready s.arr p s.d
abbrev spec := S.spec s.b
abbrev Place := Places p s.spec.width s.spec.Wire s.spec.Lane

abbrev rack := S.rack s.b

def home (w : s.Index) (x : s.Site) : s.Place :=
  fun i => Coset.mk _ (x.plate.frame w i)

def bill (ξ : S.clock.Panel → ℝ) :=
  ∑ i, voice S s.b s.d.color i * ξ i

structure Course (σ : Type) where
  code : s.Index → Code p s.spec.width s.spec.Wire σ s.spec.Lane
  load : Card s → Load p s.spec.width s.spec.Wire σ
  dest : s.Index → Card s → s.Place

namespace Course
variable {s} (q : Course s σ)

def net (φ : σ → ℝ) := ∑ w : s.Index, (s.slab w).mass * (q.code w).ask φ

structure Runs (G : Fuel) (W : World) : Prop where
  license w : (q.code w).License G W.N
  legal {x : Card s} : x.Legal W → (q.load x).Legal W
  walk {x : Card s} : x.Legal W → ∀ w, (q.code w).Walk (q.load x) (s.home w x.site) (q.dest w x)
  bare {x : Card s} : x.Bare → (q.load x).Bare
  flat (x y) : (q.load x).Align (q.load y)
  link {r : ℝ} : r ∈ Set.Icc 0 W.P → ∀ {x y}, Card.Link W r x y →
    Load.Link W r (q.load x) (q.load y)
  lit {X : Sheet p} {x} : Card.Lit X x → Load.Lit X (q.load ∘ x)
  dest {X : Sheet p} {x} : Card.Lit X x → ∀ w i, Gleam X (fun z => q.dest w (x z) i)
  estimate {r : ℝ} : r ∈ Set.Icc 0 W.P → ∀ {x y : Card s}, x.Legal W → y.Legal W → Card.Link W r x y →
    |q.net ((q.load y).value - (q.load x).value) - s.bill (y.volt - x.volt)| ≤ W.err * r / 2

end Course

abbrev jump (k : ℤ) : Move p s.spec.width s.spec.Wire := Move.twist k

def Hit (u : ℝ) (a : s.Index × ℤ) :=
  (s.slab a.1).Hit p a.2 (u + s.slice.shift)

structure Runway (G B : Fuel) (W : World) : Prop where
  ready : s.Ready
  bounds {u} : u ∈ slit p → ∀ {a}, s.Hit u a → G.Bounds B (s.jump a.2).rate
  ok : B.Ok
  cal : Cal p s.Axis W s.slice (B.gear W (Bell.factor s.Axis))

open scoped Berk
def Chime (W : World) :=
  ∀ {X : Sheet p} {x}, Card.Lit X x → (∀ z, (x z).Legal W) →
    ∀ a : Berk X.A, ∃ Λ, ∀ᶠ z in a.cn (K p), (s.path (x z).site).Λ = Λ

abbrev RackFrame := Fr p s.Axis

structure Cuts where
  loc : ℝ → s.Index × ℤ
  step : StepOn loc (slit p)
  hit u : s.Hit u (loc u)

variable {s}

lemma cover (h : s.Ready) : Slab.Cover p s.slab :=
  s.q.shape.slab_cover h _

lemma cuts (h : s.Ready) : Nonempty s.Cuts := by
  obtain ⟨f, hf, h⟩ := (cover h).selector s.slice.shift
  exact ⟨f, hf, h⟩

namespace Cuts

variable (d : s.Cuts)

abbrev slab (u : ℝ) := (d.loc u).1
abbrev jump (u : ℝ) := s.jump (d.loc u).2
abbrev up (u : ℝ) (v : s.Place) := (d.jump u).lat ∘ v

open Coil Scope Matrix
open Matrix.GeneralLinearGroup (scalar)

def split (u : ℝ) : s.RackFrame :=
  twist p (d.loc u).2 (l.splitBasis s.b)

def anchor (u : ℝ) (x : s.Site) : s.RackFrame :=
  Fr.rat (x.plate.ref s.b) *
    scalar _ (amplitude s.d x.plate.z s.b (u + s.slice.shift)) * (d.split u)⁻¹

lemma step_anchor : StepOn d.anchor (slit p) := by
  exact (d.step.pair (step_amplitudes s.d s.b s.slice.shift)).map fun y (x : s.Site) =>
    Fr.rat (x.plate.ref s.b) * scalar _ (y.2 x.plate.z) *
      (twist p y.1.2 (l.splitBasis s.b))⁻¹

lemma anchor_eq (u) {x y : s.Site} (h : x.label = y.label) :
    d.anchor u x = d.anchor u y := by
  have e : x.plate.h = y.plate.h := by
    change x.base = y.base
    simp [Quake.Site.base, h]
  have eg (b) : x.plate.ref b = y.plate.ref b := by
    cases b
    · simp [Plate.ref, Plate.mainRat, e]
    · rfl
  unfold anchor
  rw [eg]; rfl

def matrix (u : ℝ) (x : s.Site) : S.Bank s.b (FrameC p) :=
  fun i => Gauge.intF (Equiv.refl _) (d.loc u).2 (x.plate.frame (d.slab u) i)

lemma take (h : s.Ready) (u) (x : s.Site) :
    (s.path x).M u =
    d.anchor u x * s.rack.fill (d.matrix u x) * d.split u := by
  refine (x.plate.traj_eq_take h (d.hit u)).trans ?_
  simp only [Plate.take, Plate.pose, Plate.stage, map_mul, map_inv, twist_scalar,
    ft_amplitude, twist_rat]
  simp only [Coil.twist, Shelf.map_fill]
  rfl

end Cuts

lemma step_mid (s : Song l) : StepOn (fun u x => (s.path x).M u) (slit p) :=
  (Scope.Plate.step_paths (l := l) (a := s.q.shape) (s := s.side) s.d s.b s.slice.shift).map
    (fun g (x : s.Site) => g x.plate)

def Seated (s : Song l) :=
  ∀ (d : s.Cuts) u (x : s.Site),
    deck (s.path x |>.M u) =
      deck (aloft s.rack (d.anchor u x) (d.up u (s.home (d.slab u) x)))

lemma seated (h : s.Ready) (hs : ∀ (d : s.Cuts) u (g : s.RackFrame), deck (g * d.split u) = deck g) :
    s.Seated := by
  intro d u x
  rw [d.take h, hs]
  refine (aloft_deck _ _ ?_).symm
  intro i
  exact (Coset.merF_mk ..).symm

end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
