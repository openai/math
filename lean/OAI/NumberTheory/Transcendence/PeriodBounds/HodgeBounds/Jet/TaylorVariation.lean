module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Thin

/-!
# The low-rank Taylor increment and uniform variation of a transport gate

*Arithmetic estimates* §11.3 finite estimates and uniformity over compact depths.

`Seam` applies `Thin` to steps at any sampling phase (and in fact
more generally at points enjoying the `Bloom` certificate).

`Clarity` concerns the width scale D before any cloud limit is taken;
take each mode count between positive constant multiples of D.
Rates, and the choices for the rank-fraction +
small-norm approximation to the *relative* variation, uniform
in the gate across bounded-depth formulas (knots in the notation
of CompositeHeights), and across register sizes, for fixed physical setup.
The gate and its inverse are arbitrary in that recipe class.

`Swell` concerns the action after cloud limit (cf. `Ripple`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems CompositeHeights PuiseuxBounds FourierGates VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter Real _root_.Topology
open scoped Matrix.Norms.L2Operator

/-- Taylor thinness for step formulas. One common space works for
all increments through the specified order, including variation
along all lines or any analytic arc. -/
def Seam : Prop :=
  ∀ {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} (m : Option (Sheet A)) (V : I → Finset A) (a : Rig B)
    (σ : qbar →+* ℂ)
    (_ready : ∀ j, Ready (B (a.i j)).C (a.W j).F (a.W j).kit a.b true),
  ∃ C : ℕ, ∀ {L : ℕ} {H H₀ : ℝ} (u : Bool → ℂ),
    (∀ᶠ z in 𝓝 u, a.Bloom m V L σ (z true) (z false) H H₀) →
    ∀ (j : a.J) {x y}, inside V (a.i j) x → inside V (a.i j) y →
    ∀ (p : a.Tip m j x) (q : a.Tip m j y)
      {X : Type} [Fintype X] [DecidableEq X] (ρ : (a.W j).G →* Equiv.Perm X) (d l t : ℕ),
      let f := step (B (a.i j)).C (a.W j).F (a.W j).kit HahnSeries.C ρ p.π q.π true d l
      ∃ W : Submodule ℂ (X × Fin d → ℂ),
        Module.finrank ℂ W ≤ C * (1 + t) * Fintype.card X ∧
        ∀ γ : ℂ → Bool → ℂ, γ 0 = u → AnalyticAt ℂ γ 0 →
          let T := fun z => evalM σ (γ z) f
          AnalyticAt ℂ T 0 ∧
          (∀ i ∈ Set.Icc 1 t, ∀ v, (tcoeff T 0 i).mulVec v ∈ W) ∧
          ∀ z : ℂ, (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff T 0 i).rank ≤
            C * (1 + t) * Fintype.card X

/-- Uniformly small phase change leads to a relative variation
decomposing as low rank plus exponentially small. -/
structure Clarified {X : Type} [Fintype X] [DecidableEq X]
    (e : Bool → ℕ+) (σ : qbar →+* ℂ) (S : Bool → ℝ)
    (C ρ N δ D : ℝ)
    (g : (Matrix X X (Puiseux Bool qbar))ˣ) : Prop where
  forward (θ : Spin) :
    AbsoluteM σ (tint e S θ) g.val ∧
    ‖evalM σ (tint e S θ) g.val‖ ≤ exp (C * D)
  inverse (θ : Spin) :
    AbsoluteM σ (tint e S θ) (g⁻¹).val ∧
    ‖evalM σ (tint e S θ) (g⁻¹).val‖ ≤ exp (C * D)
  cancel (θ : Spin) :
    evalM σ (tint e S θ) (g⁻¹).val * evalM σ (tint e S θ) g.val = 1
  cross (θ φ : Spin) (near : dist θ φ ≤ δ) :
    ∃ R₁ R₂ : Matrix X X ℂ,
      evalM σ (tint e S θ) (g⁻¹).val * evalM σ (tint e S φ) g.val - 1 = R₁ + R₂ ∧
      ↑R₁.rank ≤ ρ * Fintype.card X ∧
      ‖R₁‖ ≤ exp (C * D) ∧
      ‖R₂‖ ≤ exp (-N * D)

def Clarity : Prop :=
  ∀ {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {s : Set (Bool → ℝ)},
  IsCompact s → (∀ S ∈ s, Surface m V a L σ S) →
  ∀ (n : ℕ) {α β : ℝ}, 0 < α → 0 < β →
    ∃ C > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ᶠ (D : ℝ) in atTop,
        ∀ S ∈ s, ∀ {X : Type} [Fintype X] [DecidableEq X]
          (g : (Matrix X X (Puiseux Bool qbar))ˣ),
          Splice (Nodes m V a true (α*D) ⌈β*D⌉₊) n g →
          Clarified (mesh a.e) σ S C ρ N δ D g

/-- Strengthening `Ripple` with uniformity also in circle depths in compact sets.
Thus also usable if 'uniform ... for bounded prescriptions' is read as
including e.g. a range of exponents for the s-circle. -/
structure Swell : Prop where
  wave [OperatorBounds] {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {s : Set (Bool → ℝ)} (compact : IsCompact s)
    (surf : ∀ S ∈ s, Surface m V a L σ S)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S ∈ s →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      Wave N ε δ R ℓ (σ.comp φ) F (Built m V a L α β R φ F)
  rated {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {s : Set (Bool → ℝ)} (compact : IsCompact s)
    (surf : ∀ S ∈ s, Surface m V a L σ S)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > (0:ℝ), ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S ∈ s →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      ∀ (X : Reg ι) (g : Fleet Bool K X), Built m V a L α β R φ F X g →
        ∀ᶠ i in F.b.U, ∀ θ, (ℓ.port (σ.comp φ) θ).Rated (F.b.t i) (C * R) (g i)

/-! ### Reading a script as a knot

Utility, e.g. to apply the finite decomposition when starting with a
script calculation (through index before specializing phases).
-/

variable {ι K : Type} {X : Reg ι}

private lemma splice_denote {R : Type} [CommRing R] {P : Leaves R} {L : ℕ}
    {G : Reg ι → Type} {i : ι} (a : ∀ Y, G Y → (Matrix (Y i) (Y i) R)ˣ)
    (s : Script G X) (h : s.All fun _ g => Splice P L (a _ g)) :
    Splice P (L + s.depth) (s.denote i a) := by
  induction s with
  | leaf => exact h
  | perm => exact ⟨.perm _, .perm _⟩
  | seq s t ih ig =>
    have k := (ih h.1).mono (Nat.add_le_add_left (le_max_left _ t.depth) L)
    have m := (ig h.2).mono (Nat.add_le_add_left (le_max_right s.depth _) L)
    exact m.mul k
  | tensor s t ih ig =>
    have k := (ih h.1).mono (Nat.add_le_add_left (le_max_left _ t.depth) L)
    have m := (ig h.2).mono (Nat.add_le_add_left (le_max_right s.depth _) L)
    exact ⟨k.1.kron m.1, k.2.kron m.2⟩
  | reindex _ _ ih =>
    have k := ih h
    exact ⟨k.1.reindex _, k.2.reindex _⟩

lemma splice_fleet [Field K] {P : Leaves (Puiseux Bool qbar)} {L : ℕ}
    (s : Script (Fleet Bool K) X) (i : ι) (φ : K →+* qbar)
    (h : s.All fun _ g => Splice P L (upU φ (g i))) :
    Splice P (L + s.depth) (upU φ (s.fleet i)) := by
  change Splice P _ (Matrix.GeneralLinearGroup.map (up φ)
    (s.denote i (fun _ g => g i)))
  rw [s.map_denote]
  exact splice_denote _ s h

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
