module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rep.GlobalCoeff
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLinear

/-!
# Descent of the split representation

The triple via regular coefficients solves the defining split formula,
hence agrees with W by injectivity of the map on adeles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Rep MGL
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

private def recipe : MGL S.n (Adele F) →ₜ* GL S.Main (Adele ℚ) where
  __ := S.triple (coeffA F)
  continuous_toFun := S.continuous_triple _ (continuous_coeffA F)

private lemma isW_recipe : S.IsW S.recipe := by
  intro g
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact S.triple_split (coeffA F) _ _ _ (coeffA_split F) g

public lemma isW_solved : S.IsW S.W := by
  have h : ∃ ρ, S.IsW ρ := ⟨_, S.isW_recipe⟩
  rw [W, dite_eq_left h]
  exact h.choose_spec

public lemma recipe_W (g) : S.W g = S.triple (coeffA F) g :=
  glMap_injective _ (Adele.map_injective _) ((S.isW_solved g).trans (S.isW_recipe g).symm)

public lemma recipe_rat (g) :
    S.W (rat g) =
      mg (algebraMap ℚ _) (S.triple (coeffQ F).toRingHom g) :=
  (S.recipe_W _).trans (S.triple_map _ (algebraMap F _) _ _ (coeffA_rat F) g)

public lemma recipe_det (g) : (S.W g).val.det = 1 := by
  let f := Adele.map (algebraMap ℚ S.E)
  let d := (S.splitAdele g, S.splitAdele g)
  have hd : (S.splitW d).val.det = 1 := by
    rw [det_splitW, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ => by rw [← det_mul, Units.mul_inv, det_one]
  apply Adele.map_injective (algebraMap ℚ S.E)
  rw [map_one, RingHom.map_det]
  change (mg f (S.W g)).val.det = 1
  rw [S.isW_solved g, Units.val_mul, Units.val_mul, det_mul, det_mul, hd, mul_one, ← det_mul,
    Units.inv_mul, det_one]

public lemma recipe_p (p : Nat.Primes) (g) :
    S.Wp p g = S.triple (coeffP F p).toRingHom (weave S.n (primePart p g)) := by
  change mg _ (S.W g) = _
  rw [recipe_W]
  exact (S.triple_map _ (RingHom.pi fun v : AbovePrime F p =>
    (Adele.eval v.1.toPlace).toRingHom) _ _ (coeffA_p F p) g).symm

public lemma recipe_real (g) :
    S.Winf g = S.triple (coeffArch F).toRingHom (weave S.n (arch g)) := by
  rw [Winf, recipe_W]
  exact (S.triple_map _ (RingHom.pi fun v => (Adele.eval (.infinite v)).toRingHom)
    _ _ (coeffA_arch F) g).symm

open _root_.Topology
open scoped Matrix.Norms.Operator

public lemma recipe_real_congr {g h} (he : arch g = arch h) :
    S.Winf g = S.Winf h := by
  rw [recipe_real, recipe_real, he]

public lemma recipe_embed : IsEmbedding (S.Winf ∘ ofArch) := by
  have he : IsEmbedding (fun x : GL S.Main ℝ => x.val) := by
    let : CompleteSpace (Matrix S.Main S.Main ℝ) := FiniteDimensional.complete ℝ _
    exact Units.isOpenEmbedding_val.isEmbedding
  rw [show S.Winf ∘ ofArch =
      (S.triple (coeffArch F).toRingHom) ∘ weave _ from
    funext fun g => (S.recipe_real _).trans
      (congrArg (_ ∘ _) (arch_ofArch g))]
  exact he.of_comp_iff.mp
    ((S.closed_triple (coeffArch F) (coeff_injective ..)).isEmbedding.comp
      (weave _).isEmbedding)

public lemma recipe_proper (p : Nat.Primes) (C : ℝ) :
    ∃ D : Set (AtPrime S.n F p), IsCompact D ∧
      ∀ g, (∀ i j, ‖(S.Wp p g).val i j‖ ≤ C) → primePart p g ∈ D := by
  let K : Set (Matrix S.Main S.Main ℚ_[p.val]) := {x | ∀ i j, ‖x i j‖ ≤ C}
  have hK : IsCompact K :=
    show IsCompact {x : S.Main → S.Main → ℚ_[p.val] | ∀ i,
      x i ∈ {y | ∀ j, y j ∈ {z | ‖z‖ ≤ C}}} from
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => by
      simpa [Metric.closedBall] using isCompact_closedBall (0 : ℚ_[p.val]) C
  refine ⟨_, ((S.closed_triple (coeffP F p) (coeff_injective ..)).comp
    (weave _).isClosedEmbedding).isCompact_preimage hK, fun g h => ?_⟩
  rw [recipe_p] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
