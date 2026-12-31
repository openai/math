module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.AlgebraicGeometry.Langlands.TateEval
public import OAI.NumberTheory.Langlands.UnitBall
public import OAI.NumberTheory.Langlands.PeriodRings

/-!
# Transport near the center of a disc: basic types of the interface

Comparison output is not filtered.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.NearDisc

open AlgebraicGeometry.Langlands

open Filter Topology

variable (p : ℕ) [Fact p.Prime]

/-- The unit disc. -/
abbrev D : Type := unitBall (Cp p)

abbrev Series : Type := TateAlg Unit (Cp p)

variable {p}

lemma norm_gal (g : Gp p) (x : Cp p) : ‖g • x‖ = ‖x‖ := by
  simpa using (isometry_smul (Cp p) g).dist_eq x 0

/-- Usual action restricted to the disc. -/
scoped instance : MulSemiringAction (Gp p) (D p) where
  smul g x := ⟨g • x.val, (mem_unitBall _).mpr (by rw [norm_gal]; exact x.property)⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul _ _ x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)

lemma val_smul (g : Gp p) (x : D p) : ((g • x : D p) : Cp p) = g • (x : Cp p) := rfl

def eval (x : D p) : Series p →ₐ[Cp p] Cp p :=
  TateAlg.eval (Cp p) (fun _ => x) (fun _ => PowerBounded.of_norm_le_one x.property)

@[simp] lemma eval_X (x : D p) : eval x (TateAlg.X ()) = (x : Cp p) :=
  TateAlg.eval_X ..

lemma norm_eval (x : D p) (f : Series p) : ‖eval x f‖ ≤ ‖f‖ :=
  TateAlg.norm_eval_le _ _ _ (fun _ => x.property) f

abbrev Mat (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A

variable {ℓ n : ℕ} [Fact ℓ.Prime] (G : Subgroup (Gp p))

/-- At each nearby point there is a linear intertwiner on its stabilizer. -/
def MatchesAway (c : G → D p → Mat n ℚ_[ℓ]) : Prop :=
  ∀ᶠ x in 𝓝 (0 : D p), ∃ M : Mat n ℚ_[ℓ], IsUnit M ∧
    ∀ g : G, g • x = x → c g x * M = M * c g 0

/-- Crystalline-period version: Frobenius-fixed, intertwining semilinear actions. -/
def MatchesHere [PeriodRings] (c : G → D p → Mat n ℚ_[p]) : Prop :=
  ∀ᶠ x in 𝓝 (0 : D p), ∃ M : Mat n (BCris p), IsUnit M ∧ M.map (BCris.phi p) = M ∧
    ∀ g : G, g • x = x →
      (c g x).map (algebraMap _ (BCris p)) * (g.val • M) =
      M * (c g 0).map (algebraMap _ (BCris p))

end OAI.NumberTheory.Langlands.NearDisc
