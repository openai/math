module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH

/-!
# Sweep potentials on a venue (P4 force:potential)

This file gives a simultaneous version of the sweep conclusion. The reader
can start with a single campsite (a family of poses and canopies); in
applications requiring both sampling and escape we can compare two sweeps
with different canopies.

The sweep approximates a scalar function of the pose ("rain") on a specified
set, up to a voltage correction. A meromorphic arc test has a budget `P`
and a relative cost `r`; the error in weak superharmonicity estimated
at the **second** scale. This feature allows unbounded iteration of escape
moves with tiny cost and/or escape with an unbounded window. This variant
is specific to the tests needed (rather than a general curvature theorem).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands
open Berk Finset
open scoped Berk

set_option autoImplicit false

variable {p : Nat.Primes}

/-- Approximate weak superharmonicity on curve interior (as in `Sampling.AW`). -/
def Sheet.AW (X : Sheet p) (ε : ℝ) (u : X.Pt → ℝ) : Prop :=
  ∃ v, (IsCurve X.A → Berk.WPSHOn (inner (K p) X.A) (-v)) ∧ ∀ z, |u z - v z| ≤ ε

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}

/-- Arrays (e.g., coefficients, voltages) indexed by slot, side, panel. -/
abbrev Arrays (S : FieldSetup F) (Z : Finset ℕ) := Z → Bool → S.clock.Panel → ℝ

def cost {Z : Finset ℕ} (w m : Arrays S Z) : ℝ :=
  ∑ k, ∑ s, ∑ i, w k s i * m k s i

structure Camp (v : Venue l y) (Z : Finset ℕ) where
  D : Type
  pose : D → v.Pose Z
  canopy (k : Z) (s : Bool) : Canopy (q := v.quake k) (s := s)
    (fun d => ((pose d).pair k).string s)

namespace Camp
variable {v : Venue l y} {Z : Finset ℕ} (c : Camp v Z)

def volt (d : c.D) : Arrays S Z := fun k s => (c.canopy k s).volt d

def Good (P : ℝ) (N : ℕ) : Prop := ∀ k s, (c.canopy k s).Good P N

structure Accent (X : Sheet p) (P r : ℝ) (N : ℕ) (f : X.Pt → c.D)
    (ξ : X.Pt → Arrays S Z) : Prop where
  label (z z') : (c.pose (f z)).label = (c.pose (f z')).label
  offset (z z') : (c.pose (f z)).offset = (c.pose (f z')).offset
  slot (k s) : (c.canopy k s).Accent X P r N f (fun z => ξ z k s)

end Camp

/-- Sweep potentials for any choice of canopies, with estimates.
`H` is the physical window (not the unit), `P` the budget for poles
(arbitrary, up to a fixed multiple of `H`). -/
structure Forecast (v : Venue l y) (Z : Finset ℕ)
    (rain : v.Pose Z → ℝ) (allowed : Set (v.Pose Z))
    (w : Arrays S Z) (H P ε : ℝ) (N : ℕ) where
  u (c : Camp v Z) : c.D → ℝ
  estimate {c : Camp v Z} (hc : c.Good P N) {d : c.D} (hd : c.pose d ∈ allowed) :
    |u c d + cost w (c.volt d) - rain (c.pose d)| ≤ ε * H
  compare {c c' : Camp v Z} (hc : c.Good P N) (hc' : c'.Good P N)
      {d : c.D} {d' : c'.D} (hd : c.pose d ∈ allowed) (he : c.pose d = c'.pose d') :
    |u c d + cost w (c.volt d) - (u c' d' + cost w (c'.volt d'))| ≤ ε * P
  arc {c : Camp v Z} (hc : c.Good P N) (X : Sheet p) {r : ℝ} (hr : r ∈ Set.Icc 0 P)
      {f : X.Pt → c.D} {ξ : X.Pt → Arrays S Z}
      (ha : c.Accent X P r N f ξ) (hf : ∀ z, c.pose (f z) ∈ allowed) :
    X.AW (ε * r) (fun z => u c (f z) - cost w (ξ z))

variable {v : Venue l y} {Z : Finset ℕ} {c : Camp v Z}
variable {H P P' ε δ : ℝ} {N N' : ℕ}

lemma Camp.Good.mono (h : c.Good P N) (hp : P ≤ P') (hn : N ≤ N') :
    c.Good P' N' :=
  fun _ _ => (h ..).mono hp hn

lemma Camp.Accent.mono {X : Sheet p} {r r' : ℝ} {f ξ}
    (h : c.Accent X P r N f ξ) (hp : P ≤ P') (hr : r ≤ r') (hn : N ≤ N') :
    c.Accent X P' r' N' f ξ :=
  ⟨h.label, h.offset, fun _ _ => (h.slot ..).mono hp hr hn⟩

lemma Sheet.AW.mono {X : Sheet p} {u} (h : X.AW ε u) (hle : ε ≤ δ) : X.AW δ u :=
  h.imp fun _ hw => ⟨hw.1, fun z => (hw.2 z).trans hle⟩

variable {rain : v.Pose Z → ℝ} {allowed allowed' : Set (v.Pose Z)} {w : Arrays S Z}

def Forecast.weaken (F₀ : Forecast v Z rain allowed w H P ε N)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (ha : allowed' ⊆ allowed) (he : ε ≤ δ) (hn : N' ≤ N) :
    Forecast v Z rain allowed' w H P δ N' where
  u := F₀.u
  estimate hc _ hd := (F₀.estimate (hc.mono le_rfl hn) (ha hd)).trans
    (mul_le_mul_of_nonneg_right he hH)
  compare hc hc' _ _ hd eq :=
    (F₀.compare (hc.mono le_rfl hn) (hc'.mono le_rfl hn) (ha hd) eq).trans
    (mul_le_mul_of_nonneg_right he hP)
  arc hc X _ hr _ _ hf hz :=
    (F₀.arc (hc.mono le_rfl hn) X hr (hf.mono le_rfl le_rfl hn) (fun z => ha (hz z))).mono
      (mul_le_mul_of_nonneg_right he hr.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
