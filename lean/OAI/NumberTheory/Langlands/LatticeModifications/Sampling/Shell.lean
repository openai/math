module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingTriangular
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Analytic input for the local sampling construction

The projection to the cut coordinates gives a finite family on a valuation
shell in `r` dimensions; we specify a retained part (smallness conditions).
We also give `r` coordinates on that family: the normal variables (slice
variables scaled to fit a wide disk). These variables do not have to give
an isomorphism somewhere.

The hypotheses for sampling on such a shell are:
* finite-degree budget after retention;
* a family of probes detecting agreement, polynomial on wide disks in
  normal variables; at the initial scale triangular;
* every point within the probe threshold of a retained point is visible in
  the retained family; moreover agreement of two retained points entails
  an agreement on initials in cut coordinates.

We do not represent geometry on the rest of the wall, the positivity
condition, or the mass calibration in this analytic part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

variable {r : ℕ} {K : Type} [NontriviallyNormedField K]

abbrev Vec (r : ℕ) (K : Type) := Fin r → K

/-- Polynomial in base variables Y and root variable T. -/
abbrev InRoot (r : ℕ) (K : Type) [CommSemiring K] :=
  Polynomial (MvPolynomial (Fin r) K)

def InRoot.fiber (h : InRoot r K) (y : Vec r K) : Polynomial K :=
  Polynomial.map (MvPolynomial.eval y) h

structure Node (r : ℕ) (K : Type) where
  y : Vec r K
  t : K

def InRoot.val (h : InRoot r K) (x : Node r K) : K :=
  (h.fiber x.y).eval x.t

def heights (y : Vec r K) : Vec r ℝ := fun i => -Real.log ‖y i‖

/-- Value group depths. -/
def vg (K : Type*) [NontriviallyNormedField K] (d : ℝ) : Prop :=
  ∃ x : K, ‖x‖ = Real.exp (-d)

def InShell (Ω : Set (Vec r ℝ)) (y : Vec r K) : Prop :=
  (∀ i, y i ≠ 0) ∧ heights y ∈ Ω

/-- Germ after restricting to a suitable open shell of depths. -/
structure Shell (r : ℕ) (K : Type) [NontriviallyNormedField K] where
  Ω : Set (Vec r ℝ)
  eqn : InRoot r K
  tests : Finset (InRoot r K × InRoot r K)
  degree : ℝ

namespace Shell

variable (S : Shell r K)

def Has (x : Node r K) : Prop :=
  InShell S.Ω x.y ∧ S.eqn.val x = 0 ∧ ∀ p ∈ S.tests, ‖p.1.val x‖ < ‖p.2.val x‖

def At (d : Vec r ℝ) (x : Node r K) : Prop :=
  S.Has x ∧ heights x.y = d

/-- Projection hypotheses. -/
structure Good : Prop where
  opens : IsOpen S.Ω
  monic : S.eqn.Monic
  sep (y : Vec r K) : InShell S.Ω y → (S.eqn.fiber y).Separable
  bound (y : Vec r K) (s : Finset K) : (∀ t ∈ s, S.Has ⟨y,t⟩) → s.card ≤ S.degree

/-- Agreement signal from a position to any wide-disk point. -/
structure Detector (r : ℕ) (K : Type) where
  z : Node r K → Vec r K
  n : ℕ
  f : Vec r K → Vec r K → Vec r K
  c : ℝ
  d : ℝ

namespace Detector

variable (T : Detector r K)

/-- Probe depth reached `a`. -/
def Hits (a : ℝ) (x : Node r K) (z : Vec r K) : Prop :=
  ∀ i, ‖T.f (T.z x) z i‖ ≤ Real.exp (-a)

def Close (x y : Node r K) : Prop := T.Hits T.d x (T.z y)

def polyInput (v : Fin r ⊕ Fin r → K) : Vec r K :=
  T.f (v ∘ Sum.inl) (v ∘ Sum.inr)

/-- Probe hypotheses, required at the sampling depths. -/
structure Works (S : Shell r K) (d : Vec r ℝ) : Prop where
  pos : 0 < T.n
  depths : 0 < T.c ∧ T.c < T.d ∧ vg K T.c ∧ vg K T.d
  poly (i) : PolyDisk (T.polyInput · i)
  monic (z) : InDisk z → MonOfPower T.n (T.f z)
  disk (x) : S.At d x → InDisk (T.z x)
  coord (i) : ∃ g h : InRoot r K, ∀ x, S.At d x →
    h.val x ≠ 0 ∧ T.z x i = g.val x / h.val x
  visible (x z) : S.At d x → InDisk z → T.Hits T.c x z →
    ∃ y, S.At d y ∧ T.z y = z
  agree (x y) : S.At d x → S.At d y → T.Hits T.c x (T.z y) →
    ∀ i, ‖x.y i - y.y i‖ < ‖x.y i‖
  equiv : Equivalence (fun x y : {x // S.At d x} => T.Close x y)

/-- Local list sufficiency. Given any point `x` at the target depths, we get a
point `y` in agreement with it. (The input construction must permit moving the low
test to this point.) The list detects any eligible function taking a low value there,
at some test point in agreement with some list member. -/
def HasList (S : Shell r K) (d : Vec r ℝ) (ε j q : ℝ)
    (eligible : (Node r K → ℝ) → Prop) : Prop :=
  ∃ ps : List (Node r K), (∀ x ∈ ps, S.At d x) ∧
    j ^ r * ps.length ≤ (1 + ε) * S.degree * (q / T.n) ^ r ∧
    ∃ δ > 0, ∀ x, S.At d x → ∃ y, S.At d y ∧ T.Close x y ∧
      ∀ v, eligible v → v y < δ →
        ∃ p ∈ ps, ∃ z, S.At d z ∧ T.Close p z ∧ v z < j * (T.d - T.c)

end Detector

/-- Required growth relative to the test-depth lower bound. Stress implies this. -/
def Supports (q : ℝ) (d : Vec r ℝ) (v : Node r K → ℝ) : Prop :=
  ∀ x, S.Has x → ∀ a : ℝ, a ≤ 0 → (∀ i, d i + a ≤ heights x.y i) → q * a ≤ v x

open Filter Topology

/-- Shell sampling conclusion as needed in P4 sm:sampler.
Widths can be taken anywhere on a suitably small open set. The detector may be
chosen after fixing widths. The slope test parameter `j` can be taken arbitrarily
small after that. The required ratio of the two detection depths depends only on
the dimension and slack. -/
def Supplies (ε ratio : ℝ) (curve : (Node r K → ℝ) → Prop) : Prop :=
  ∀ U ⊆ S.Ω, IsOpen U → U.Nonempty →
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∀ d ∈ W, (∀ i, vg K (d i)) →
        ∀ (T : Detector r K), T.Works S d → ratio * T.c < T.d →
          ∀ q > 0, ∀ᶠ j in 𝓝[>] (0 : ℝ),
            T.HasList S d ε j q (fun v => curve v ∧ S.Supports q d v)

end Shell

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
