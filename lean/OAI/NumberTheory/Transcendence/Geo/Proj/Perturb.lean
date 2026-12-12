module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Separates
public import OAI.NumberTheory.Transcendence.Geo.Proj.Jet

/-!
# Perturbing while fixing jets at finitely many points

For a scheme embedded in projective space, construct a family of homogeneous
polynomials vanishing to prescribed orders at rational points, yet separating
first-order jets at all other points.
-/

public section
noncomputable section

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry.PSpace

open MvPolynomial hiding X

variable {T : Scheme.{0}} {K : Type} [Field K] {ι : Type}
  (f : T ⟶ Sp K) {g : T ⟶ PSpace ι} {s : ι → T.Raw}

local notation "Z" => MvPolynomial.X

private def wedge (s : ι → T.Raw) (x : T.pt K) (ij : ι × ι) : MvPolynomial ι K :=
  Z ij.1 * C (x.eval (s ij.2)) - Z ij.2 * C (x.eval (s ij.1))

private theorem homog_wedge (x : T.pt K) (ij : ι × ι) : (wedge s x ij).IsHomogeneous 1 :=
  ((isHomogeneous_X ..).mul (isHomogeneous_C ..)).sub
    ((isHomogeneous_X ..).mul (isHomogeneous_C ..))

private theorem wedge_mem {x : T.pt K} (hx : f.pt x = Sp.pt (.id K)) (ij : ι × ι) :
    f.polyRaw s (wedge s x ij) x.support ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff x.evalOs, ← x.eval_def]
  simp [wedge, hx, mul_comm]

variable [Mono (prod.lift f g)]

private theorem exists_wedge (h : HasCoords g s) {x : T.pt K}
    (hx : f.pt x = Sp.pt (.id K)) {z : T} (hne : z ≠ x.support) :
    ∃ ij, IsUnit (f.polyRaw s (wedge s x ij) z) := by
  obtain ⟨A, _, y, rfl⟩ : ∃ (A : Type) (_ : Field A) (y : T.pt A), y.support = z :=
    ⟨_, _, (T.ptOs z).map (IsLocalRing.residue _),
      by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]⟩
  by_contra! hn
  let a := (f.pt y).toRingHom
  have ef : f.pt y = f.pt (x.map a) := by
    rw [Scheme.pt.pt_map, hx, Sp.pt_map, RingHom.comp_id, Sp.pt_toRingHom]
  have eg : g.pt y = g.pt (x.map a) := by
    rw [Scheme.pt.pt_map]
    refine ((h.rep y).eq_iff_cross ((h.rep x).map a)).mpr fun i j => ?_
    specialize hn (i,j)
    rw [← isUnit_map_iff y.evalOs, ← y.eval_def, isUnit_iff_ne_zero, not_ne_iff] at hn
    simpa [wedge, sub_eq_zero, a] using hn
  have e : y = x.map a := by
    apply Scheme.pt.ext
    rw [← cancel_mono (prod.lift f g), prod.comp_lift, prod.comp_lift]
    exact congrArg₂ prod.lift (congrArg Scheme.pt.hom ef) (congrArg Scheme.pt.hom eg)
  exact hne ((congrArg Scheme.pt.support e).trans (x.support_map a))

theorem HasCoords.perturb [Finite ι] (h : HasCoords g s)
    {κ : Type} [Fintype κ] {x : κ → T.pt K}
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id K))
    {m : κ → ℕ} {n : ℕ} (hn : ∑ i, m i < n) :
    ∃ (τ : Type) (p : τ → MvPolynomial ι K),
      Finite τ ∧
      (∀ j, (p j).IsHomogeneous n) ∧
      (∀ i j, f.polyRaw s (p j) (x i).support ∈ maximalIdeal _ ^ m i) ∧
      ∀ z, (∀ i, z ≠ (x i).support) → f.JetSeparatesAt z (f.polyRaw s ∘ p) := by
  classical
  let r := n - ∑ i, m i
  let w (j : κ → ι × ι) := ∏ i, wedge s (x i) (j i) ^ m i
  have hw (j) : (w j).IsHomogeneous (∑ i, m i) :=
    IsHomogeneous.prod _ _ _ fun i _ => by simpa using (homog_wedge (s := s) (x i) _).pow (m i)
  refine ⟨(Fin r → ι) × (κ → ι × ι), fun j => (∏ a, Z (j.1 a)) * w j.2,
    inferInstance, fun j => ?_, fun i j => ?_, fun z hz => ?_⟩
  · have : (∏ a, (Z (j.1 a) : MvPolynomial ι K)).IsHomogeneous
        (∑ _ : Fin r, 1) := IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X ..
    simpa [r, Nat.sub_add_cancel hn.le] using this.mul (hw j.2)
  · rw [map_mul, Pi.mul_apply]
    apply Ideal.mul_mem_left
    unfold w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, Pi.mul_apply]
    apply Ideal.mul_mem_right
    rw [map_pow, Pi.pow_apply]
    exact Ideal.pow_mem_pow (wedge_mem f (hx i) _) _
  · simp only [Function.comp_def, map_mul, map_prod, Scheme.Hom.polyRaw_X]
    refine ((h.jetSeparatesAt f z).pow (show 0 < r from Nat.sub_pos_of_lt hn)).mul
      (t := fun j => f.polyRaw s (w j)) ?_
    choose j hj using fun i => exists_wedge f h (hx i) (hz i)
    use j
    simp only [w, map_prod, map_pow, Finset.prod_apply, Pi.pow_apply]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      (fun i _ => (hj i).pow _)

end AlgebraicGeometry.PSpace
