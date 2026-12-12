module
public import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TensorWeights

/-!
# Tensor orbit coordinates and the grading defect

A rational tensor with stabilizer G realizes GL/G as a tensor orbit.
An equivariant splitting of the orbit differential gives coordinates for
the component of an infinitesimal diagonal action transverse to G.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.ClassNumber

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- A regular function over ℚ on GL/G that is homogeneous under left
diagonal scaling. -/
structure IsHomogeneousInvariant (G : Subgroup (GL n ℂ)) (w : Weight n)
    (f : GL n ℂ → ℂ) : Prop where
  regular : Regular f
  twist_eval (σ : GalC) (q) : twist σ (f q) = f (twist σ q)
  right (q : GL n ℂ) (g : G) : f (q * g.val) = f q
  scale (d : n → ℤ) (z : ℂˣ) (q) :
    f (weightDiag d z * q) = (z : ℂ) ^ w d * f q

namespace IsHomogeneousInvariant

variable {w v : Weight n} {f g : GL n ℂ → ℂ}

lemma zero : IsHomogeneousInvariant G w (fun _ => 0) :=
  ⟨regular_const, fun _ _ => twist_zero _, fun _ _ => rfl, fun _ _ _ => (mul_zero _).symm⟩

lemma const (c : ℚ) : IsHomogeneousInvariant G 0 (fun _ => c) :=
  ⟨regular_const, fun σ _ => map_ratCast σ c, fun _ _ => rfl, by simp⟩

lemma add (hf : IsHomogeneousInvariant G w f) (hg : IsHomogeneousInvariant G w g) : IsHomogeneousInvariant G w (fun q => f q + g q) where
  regular := hf.regular.add hg.regular
  twist_eval _ _ := by rw [twist_add, hf.twist_eval, hg.twist_eval]
  right _ _ := by rw [hf.right, hg.right]
  scale _ _ _ := by rw [hf.scale, hg.scale, mul_add]

lemma mul (hf : IsHomogeneousInvariant G w f) (hg : IsHomogeneousInvariant G v g) :
    IsHomogeneousInvariant G (w + v) (fun q => f q * g q) where
  regular := hf.regular.mul hg.regular
  twist_eval _ _ := by rw [twist_mul, hf.twist_eval, hg.twist_eval]
  right _ _ := by rw [hf.right, hg.right]
  scale d z _ := by
    rw [hf.scale, hg.scale, AddMonoidHom.add_apply, zpow_add₀ z.ne_zero]; ring

lemma cmul (hf : IsHomogeneousInvariant G w f) (c : ℚ) : IsHomogeneousInvariant G w (fun q => c * f q) := by
  simpa only [zero_add] using (const c).mul hf

lemma sum {ι : Type*} {f : ι → GL n ℂ → ℂ} (s : Finset ι)
    (hf : ∀ i, IsHomogeneousInvariant G w (f i)) : IsHomogeneousInvariant G w (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (G := G) (w := w))
  | insert _ _ hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf _).add ih

end IsHomogeneousInvariant

/-- An equivariant split presentation of G as a vector stabilizer. -/
structure OrbitPresentation (G : Subgroup (GL n ℂ)) where
  e : TensorExpr
  base : e.idx n → ℂ
  rat : IsRationalPoint ℚ base
  stabilizer (g) : g ∈ G ↔ tensorRepresentation e g base = base
  split : (e.idx n → ℂ) →ₗ[ℂ] Matrix n n ℂ
  inverse (X) : orbitDifferential e base (split (orbitDifferential e base X)) = orbitDifferential e base X
  equiv (g : G) (w) : split (tensorRepresentation e g.val w) = adjointRepresentation g.val (split w)
  split_twist (σ : GalC) (w) : twist σ (split w) = split (twist σ w)

lemma rationalRepresentation_adjoint (G : Subgroup (GL n ℂ)) : RationalRepresentation (adjointRepresentation.comp G.subtype) where
  regular := coeffRegular_ambientAd G
  twist_map σ g g' hg w := (adjointRepresentation_twist σ g.val w).trans (by rw [hg]; rfl)

theorem exists_orbitPresentation [Chevalley]
    (hz : ZClosed (G : Set (GL n ℂ)))
    (hd : DefinedOver ℚ (G : Set (GL n ℂ))) (hr : Reductive G) :
    Nonempty (OrbitPresentation G) := by
  obtain ⟨e,v,hv,-,he⟩ := exists_rational_tensor_stabilizer hz hd hr
  obtain ⟨p,hp,hg,ht⟩ := exists_equivariant_generalized_inverse
    ((LinearEquiv.curry ℂ ℂ n n).trans (Matrix.ofLinearEquiv ℂ)) (fun _ _ => rfl)
    hd hr (rationalRepresentation_eval G e) (rationalRepresentation_adjoint G) (orbitDifferential e v)
    (fun g X => by
      have h := orbitDifferential_equivariant e g.val v X
      rwa [show tensorRepresentation e g.val v = v from (he _).mp g.prop] at h)
    (fun σ X => by rw [orbitDifferential_twist, hv σ (.rat _)])
  exact ⟨⟨e,v,hv,he,p,hp,hg,ht⟩⟩

namespace OrbitPresentation

variable (P : OrbitPresentation G)

/-- Transport the vector and the splitting along q. -/
def orbitVector (q : GL n ℂ) := tensorRepresentation P.e q P.base

def transportedSplitting (q : GL n ℂ) : (P.e.idx n → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
  adjointRepresentation q ∘ₗ P.split ∘ₗ tensorRepresentation P.e q⁻¹

lemma orbitVector_mul (p q) : P.orbitVector (p * q) = tensorRepresentation P.e p (P.orbitVector q) := by
  rw [orbitVector,map_mul]; rfl

lemma orbitVector_eq_iff (p q) : P.orbitVector p = P.orbitVector q ↔ q⁻¹ * p ∈ G := by
  obtain ⟨g,rfl⟩ : ∃ g, p = q * g := ⟨q⁻¹ * p, by simp⟩

  rw [P.orbitVector_mul, inv_mul_cancel_left, P.stabilizer]
  have hi : Function.LeftInverse (tensorRepresentation P.e q⁻¹) (tensorRepresentation P.e q) := fun x => by simp
  exact hi.injective.eq_iff

lemma transportedSplitting_inverse (q X) :
    orbitDifferential P.e (P.orbitVector q) (P.transportedSplitting q (orbitDifferential P.e (P.orbitVector q) X)) = orbitDifferential P.e (P.orbitVector q) X := by
  obtain ⟨X,rfl⟩ : ∃ Y, X = adjointRepresentation q Y := ⟨adjointRepresentation q⁻¹ X, by simp⟩
  simp [transportedSplitting, orbitVector, orbitDifferential_equivariant, P.inverse]

lemma transportedSplitting_mul_stabilizer (q) (g : G) (w) : P.transportedSplitting (q * g.val) w = P.transportedSplitting q w := by
  have h := P.equiv g⁻¹
  rw [Subgroup.coe_inv] at h
  simp [transportedSplitting, h]

lemma transportedSplitting_twist (σ : GalC) (q w) :
    twist σ (P.transportedSplitting q w) = P.transportedSplitting (twist σ q) (twist σ w) := by
  simp [transportedSplitting, adjointRepresentation_twist, P.split_twist, tensorRepresentation, twist_rep]

lemma transportedSplitting_mul (p q w) :
    P.transportedSplitting (p * q) w = adjointRepresentation p (P.transportedSplitting q (tensorRepresentation P.e p⁻¹ w)) := by
  simp [transportedSplitting]

lemma orbitVector_invariant (i) : IsHomogeneousInvariant G (weight P.e i) (fun q => P.orbitVector q i) where
  regular := P.e.regular_eval.coeff_toRep P.base (LinearMap.proj i)
  twist_eval σ q := congrFun ((twist_rep P.e σ q P.base).trans
    (by rw [P.rat σ (.rat _)]; rfl)) i
  right q g := congrFun ((P.orbitVector_eq_iff ..).mpr (by simp)) i
  scale d z q := by rw [P.orbitVector_mul, tensorRepresentation_weightDiag]

lemma regular_transportedSplitting (w) : Regular (fun q => P.transportedSplitting q w) := by
  have hw : VRegular (fun q => tensorRepresentation P.e q⁻¹ w) :=
    (coeffRegular_iff.mp P.e.regular_eval.coeff_toRep w).comp regular_id'.inv
  have ha (X : Matrix n n ℂ) : VRegular (fun q => adjointRepresentation q X) :=
    (coeffRegular_iff.mp (coeffRegular_ambientAd ⊤) X).comp
      (regular_subtype_iff.mpr regular_id')
  have := VRegular.apply ha (hw.map P.split)
  exact vRegular_matrix.mp this

def splittingWeight (i : P.e.idx n) (a b : n) : Weight n := coordinateWeight a - coordinateWeight b - weight P.e i

lemma transportedSplitting_invariant (i) (a b) :
    IsHomogeneousInvariant G (P.splittingWeight i a b) (fun q => P.transportedSplitting q (Pi.single i 1) a b) where
  regular := regular_matrix_iff.mp (P.regular_transportedSplitting _) a b
  twist_eval σ q := by
    have : twist σ (Pi.single i 1 : P.e.idx n → ℂ) = Pi.single i 1 := by
      funext j; change σ _ = _
      simp [Pi.single_apply]
    exact congrArg (fun X => X a b) ((P.transportedSplitting_twist σ q _).trans (by rw [this]))
  right _ _ := by rw [P.transportedSplitting_mul_stabilizer]
  scale d z q := by
    have he : tensorRepresentation P.e (weightDiag d z)⁻¹ (Pi.single i 1) =
        (((z : ℂ) ^ weight P.e i d)⁻¹) • Pi.single i 1 := by
      funext j
      rw [← map_inv, tensorRepresentation_weightDiag]
      by_cases h : j = i <;> simp [h]

    rw [P.transportedSplitting_mul, he, adjointRepresentation_weightDiag, map_smul, Matrix.smul_apply, smul_eq_mul]
    rw [show P.splittingWeight i a b d = d a - d b - weight P.e i d from rfl,
      zpow_sub₀ z.ne_zero (_ - _), div_eq_mul_inv, mul_assoc]

/-- The defect of invariance under the proposed grading diagonalGenerator,
as an infinitesimal matrix (so H−A actually infinitesimally
stabilizes the vector). -/
def gradingDefect (h : n → ℤ) (q) :=
  P.transportedSplitting q (orbitDifferential P.e (P.orbitVector q) (diagonalGenerator h))

lemma gradingDefect_eq_sum (h q a b) :
    P.gradingDefect h q a b =
      ∑ i, ((weight P.e i h : ℂ) * P.orbitVector q i) * P.transportedSplitting q (Pi.single i 1) a b := by
  rw [gradingDefect, pi_eq_sum_univ' (orbitDifferential _ _ _), map_sum, Matrix.sum_apply]
  simp_rw [map_smul, Matrix.smul_apply, smul_eq_mul, orbitDifferential_diagonalGenerator]

lemma gradingDefect_invariant (h a b) :
    IsHomogeneousInvariant G (coordinateWeight a - coordinateWeight b) (fun q => P.gradingDefect h q a b) := by
  simp_rw [gradingDefect_eq_sum]
  apply IsHomogeneousInvariant.sum
  intro i
  have := ((P.orbitVector_invariant i).cmul (weight P.e i h)).mul (P.transportedSplitting_invariant i a b)
  rwa [splittingWeight, add_sub_cancel, Rat.cast_intCast] at this

lemma gradingDefect_eq_zero_of_le (h q)
    (hv : ∀ i, weight P.e i h < 0 → P.orbitVector q i = 0)
    (hr : ∀ i a b, P.splittingWeight i a b h < 0 → P.transportedSplitting q (Pi.single i 1) a b = 0)
    (a b : n) (hab : h a ≤ h b) :
    P.gradingDefect h q a b = 0 := by
  rw [gradingDefect_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  rcases lt_trichotomy (weight P.e i h) 0 with hw|hw|hw
  · rw [hv _ hw, mul_zero, zero_mul]
  · rw [hw, Int.cast_zero, zero_mul, zero_mul]
  · have : P.splittingWeight i a b h < 0 :=
      show h a - h b - weight P.e i h < 0 by omega
    rw [hr _ _ _ this, mul_zero]

lemma orbitVector_eq_zero_of_nonzero_weight (h q u)
    (he : adjointRepresentation u (diagonalGenerator h - P.gradingDefect h q) = diagonalGenerator h)
    (i) (hi : weight P.e i h ≠ 0) :
    P.orbitVector (u * q) i = 0 := by
  have h0 : orbitDifferential P.e (P.orbitVector (u*q)) (diagonalGenerator h) = 0 := by
    rw [← he, P.orbitVector_mul, orbitDifferential_equivariant, map_sub, gradingDefect, P.transportedSplitting_inverse, sub_self, map_zero]
  have hh := congrFun h0 i
  rw [orbitDifferential_diagonalGenerator, Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hi)

end OrbitPresentation
end OAI.NumberTheory.Transcendence.Groups.ClassNumber
