module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms
public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.MGL.Concrete

/-!
# Laws of W

Recognition inside matrices (no denominators required for defining equations),
integral structures at every finite place (including ramified and bad-level), and
real bounds/charts. See also `Shear` for formulas on shear and arch scalar.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix MGL _root_.Topology
open scoped Matrix.Norms.Operator
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

namespace FieldSetup

/-- Arithmetic, level and real properties of the faithful representation. -/
structure WLaws : Prop where
  split : S.IsW S.W
  det (g) : (S.W g).val.det = 1
  rational (g) :
    ∃ d : GL S.Main ℚ, mg (algebraMap ℚ _) d = S.W (rat g)
  recognition :
    ∃ ps : Finset (MvPolynomial (S.Main × S.Main) ℚ),
      (∀ P ∈ ps, ∀ g, MvPolynomial.aeval (fun x => (S.Winf g).val x.1 x.2) P = 0) ∧
      ∀ d : Matrix S.Main S.Main ℚ,
        (∀ P ∈ ps, MvPolynomial.aeval (fun x => d x.1 x.2) P = 0) →
        d.det = 1 ∧ ∃ g, (S.W (rat g)).val = d.map (algebraMap ℚ _)
  guild : S.Guild
  level (g) (p : Nat.Primes) :
    Whole ((S.shearP p)⁻¹ * S.Wp p g * S.shearP p) ↔
      primePart p g ∈ S.Kp p
  proper (p : Nat.Primes) (C : ℝ) :
    ∃ D : Set (AtPrime S.n F p), IsCompact D ∧
      ∀ g, (∀ i j, ‖(S.Wp p g).val i j‖ ≤ C) → primePart p g ∈ D
  real_congr {g h} : arch g = arch h → S.Winf g = S.Winf h
  real_embedding : IsEmbedding (S.Winf ∘ ofArch)
  bound : ∃ C > (0 : ℝ), ∀ g, ‖(S.Winf g).val‖ ≤ C * height g

end FieldSetup

class HaveRep : Prop where
  law {F : Type} [Field F] [NumberField F] (S : FieldSetup F) : S.WLaws

class HaveOkLie : Prop where
  law {F : Type} [Field F] [NumberField F] (S : FieldSetup F) : S.OkLie

lemma FieldSetup.rep [HaveRep] : S.WLaws := HaveRep.law S

end OAI.NumberTheory.Langlands.LatticeModifications
