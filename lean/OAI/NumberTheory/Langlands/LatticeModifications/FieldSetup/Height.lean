module

public import OAI.NumberTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import OAI.NumberTheory.Langlands.Offset

/-!
# Trajectory height bounds

Use lattices based at the marking itself. Bounds include both the
short-time bounds for activation and deeper bounds for pricing calculations
in comparison tests. The latter apply under an additional shallowness
hypothesis. See P4 `jets:cusp`, `force:calibrate`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix MGL _root_.MeasureTheory Period

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Labels with a representative in the given finite level range
and of controlled height (centered). -/
def roof (K : Set (FinGL S.n F)) (H : ℝ) : Set (AutoSpace S.n F) :=
  {x | ∃ g, toAuto g = x ∧ detNorm g = 1 ∧ finite g ∈ K ∧ height g ≤ H}

lemma roof_mono {K K'} {H H'} (hK : K ⊆ K') (hH : H ≤ H') :
    S.roof K H ⊆ S.roof K' H' := by
  rintro x ⟨g,rfl,a,b,c⟩
  exact ⟨g,rfl,a,hK b,c.trans hH⟩

structure RoofLaws : Prop where
  covers {D : Set (AutoSpace S.n F)} (h : IsCompact D) :
    ∃ K, IsCompact K ∧ ∃ H, 1 ≤ H ∧ D ⊆ S.roof K H
  compact {K} (hK : IsCompact K) (H) : IsCompact (S.roof K H)
  tail : ∃ K, IsCompact K ∧ ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ H, 1 ≤ H →
    (markMeasure S.n F).real (S.roof K H)ᶜ ≤ C * H ^ (-δ)
  move {K} (hK : IsCompact K)
      {D : Set (MGL S.n (Adele F))} (hD : IsCompact D) :
    ∃ K', IsCompact K' ∧ ∃ C ≥ (1 : ℝ), ∀ H x, x ∈ S.roof K H →
      ∀ g ∈ D, g • x ∈ S.roof K' (C * H)

namespace Scope.Plate

variable {S} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s)

/-- Center lattice for reading. -/
def ref : ∀ b : Option S.clock.Aux, GL (S.Idx b) ℚ_[p.val]
  | none => X.mainRat
  | some _ => 1

/-- Reference scaled down by pⁿ. -/
def rung (b) (n : ℤ) := uniform p _ ^ n * X.ref b

def period (d : S.Dial) (b) (n : ℤ) :=
  (X.traj d b).Λ.atP (X.rung b n)

/-- Enough denominators cleared on last vertex to this depth. -/
def Clear (n : ℕ) (t : ℝ) : Prop :=
  ∀ i : S.Emb,
    let g := X.vertex (Fin.last _) i
    Fr.IntM t (p.val ^ n • g.val) ∧ Fr.IntM t (p.val ^ n • (g⁻¹).val)

/-- Reduction in a bounded tier. -/
def Thick (n : ℕ) : Prop := ∃ t > 0, X.Clear n t

/-- Tags agree with residual through depth t. -/
def Shallow (t : ℝ) : Prop :=
  ∀ i, (X.z i).val - p.val ∈ Fr.ideal p t

/-- Trajectory has germ bounds between rungs. -/
def Guarded (d : S.Dial) (m : ℕ) : Prop :=
  ∀ b j, ∃ D > 0, Fr.Bounds (X.rung b (-m)) (X.rung b m) (X.path d b j).M D

end Scope.Plate

namespace Scope

variable {S}

/-- Height laws for trajectories. All clock colors treated as folded,
but no ordering needed here. -/
structure HeightLaws {p : Nat.Primes} (l : S.Scope p) : Prop where
  exists_thick {a s} (X : l.Plate a s) : ∃ n, X.Thick n
  clear {a s} {X : l.Plate a s} (hx : X.Realized)
      {n t} (h : X.Clear n t) (ht : 0 < t) (k : ℕ)
      (hz : X.Shallow (t * (p.val : ℝ) ^ k)) :
    X.Clear (n + k * Fintype.card S.Leg) (t * (p.val : ℝ) ^ k)

  bounds (B : ℝ) :
    ∃ c > (0 : ℝ), ∃ r : ℕ,
    ∀ {a s} {X : l.Plate a s}, X.Realized →
      ∀ {n t}, 0 < t → t ≤ Digit.logP p → X.Shallow t → X.Clear n t →
      ∀ {u : S.clock.Color}, ‖u‖ ≤ B → ∀ v b j {m : ℕ}, n + r ≤ m →
        Fr.Bounds (X.rung b (-m)) (X.rung b m)
          (X.path (S.dial u v) b j).M (c * t * Real.exp (-j))
  guarded (B : ℝ) :
    ∃ r : ℕ, ∀ {a s} {X : l.Plate a s}, X.Realized →
      ∀ {n}, X.Thick n →
      ∀ {u : S.clock.Color}, ‖u‖ ≤ B → ∀ v {m}, n + r ≤ m →
        X.Guarded (S.dial u v) m
  period_vol {a s} (X : l.Plate a s) (d b m) :
    (X.period d b m).ml.vol =
      ((p.val : ℝ) ^ m * Real.exp (-(b.elim d.mainR d.auxR))) ^ Fintype.card (S.Idx b)
  period_thick (B : ℝ) (n : ℕ) {K} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ {a s} {X : l.Plate a s}, X.Thick n →
      ∀ {H}, 1 ≤ H → toAuto X.h ∈ S.roof K H →
      ∀ {u : S.clock.Color}, ‖u‖ ≤ B → ∀ v b m,
        (X.period (S.dial u v) b m).Thick (C * H * (p.val : ℝ) ^ m.natAbs)
  compact_bound (B : ℝ) (n : ℕ) {D} (hD : IsCompact D) :
    ∃ C > (0 : ℝ), ∀ {a s} {X : l.Plate a s}, X.Realized →
      X.Thick n → toAuto X.h ∈ D →
      ∀ {u : S.clock.Color}, ‖u‖ ≤ B → ∀ v b j,
        (X.path (S.dial u v) b j).Bounded C

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

