module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# The generic cube-cut

A cube at one string pair (per slot), scanner-worker product
with drum extras allowed, can be replaced by a **generic** cut:
cost known up to vanishing relative error, tightly covers the
slightly enlarged cube, lands by arrays in the original cube.

Paper 4, in particular the beginning of `box:tag`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}
variable {U : UFrame I} [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

namespace Station

/-- Arch resolution multiplier. -/
def facets (r : Station I l y) (q : Gears) (A : Badges) (i : I) :=
  ∏ b ∈ A, q.density (r.x b) (r.micro i b) * q.mu (r.x b) (r.micro i b)

omit [GenericKit] in
lemma facets_pos (r : Station I l y) (q : Gears) (A : Badges) (i : I) :
    0 < r.facets q A i := Finset.prod_pos fun _ _ => by positivity

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

variable (r : Station I l y) (q : Gears) (A : Badges)

def cashbox (c : Capsule C (r.poses A)) (i : I) :=
  c.mass i * r.facets q A i

lemma cashbox_pos (c : Capsule C (r.poses A)) (i : I) :
    0 < r.cashbox q A c i := mul_pos (c.mass_pos i) (r.facets_pos q A i)

variable (U)

/-- Shared countable menu of offset tuples (indexing accuracy).
Cardinality budget is allowed to depend on the requested accuracy. -/
structure Dots (r : Station I l y) (U : UFrame I) (q : Gears) (A : Badges) where
  dots : ℕ → I → Finset (Badge → Offset S.n F)
  mem (m) : ∀ᶠ i in U.f, ∀ g ∈ dots m i, ∀ b ∈ A,
    g b ∈ (S.chartAt (r.x b).style).cube (r.sideLen i b)
  count (m) : ∃ k : ℝ, ∀ᶠ i in U.f, (dots m i).card ≤ k * r.facets q A i

structure Gem (r : Station I l y) (U : UFrame I) (q : Gears) (A : Badges)
    (o : r.Dots U q A) (c : Capsule C (r.poses A)) where
  cap (i : I) (x : r.poses A i) : Sb (gen (C i) (c.bundle i))
  ratio {k f} (one : A.slots = {k}) (fast : r.Fast U A k f) :
    Tendsto (fun i => r.cashbox q A c i / c.unit i / r.sideMass i f *
      ∏ j, ((r.x f).speed (r.micro i f) * r.walk f j)) U.f (𝓝 (r.s0.sigma A))
  cost (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
      |rk (cap i x) - r.cashbox q A c i| ≤ ε * r.cashbox q A c i
  cover (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
      ∀ g : Badge → Offset S.n F,
      (∀ b ∈ A, g b ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b))) →
        gap (c.cut i {x with offset := g}) (cap i x) ≤ ε * c.mass i
  land (m n : ℕ) :
    ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n → ∀ W, ∀ h ∈ Set.Icc (0:ℝ) W,
      gap (genTail W h (cap i x))
        ((o.dots m i).sup fun g => genTail W h (c.cut i {x with offset := g})) ≤
          (m+1:ℝ)⁻¹ * h * r.cashbox q A c i

end Station

def Fleet.Gems (f : Fleet R p) (l : S.Scope p) : Prop :=
  let q := f.gears S.chassis
  ∀ {I : Type u} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape} {r : Station I l y} {A : Badges},
    r.Valid U A →
    (∀ᶠ i in U.f, 1 ≤ r.facets q A i) ∧
    ∃ o : r.Dots U q A,
    ∀ {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
      [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ (P : Reserve) (d : Drum S I) (t : d.Tape A), d.Good r U t →
      Nonempty (r.Gem U q A o (d.capsule r D q P A t))

end OAI.NumberTheory.Langlands.LatticeModifications
