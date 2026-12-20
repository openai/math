module

public import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.AV.Pivot

/-!
# Galois-equivariant polynomial representatives

For each degree we fix a section of the evaluation map, i.e. a choice of
homogeneous polynomial representative of each form on a PV. This choice
is linear and commutes with all ambient automorphisms preserving the PV.
Indeed, we can insist that coefficients at certain pivot monomials vanish.
-/

@[expose] public section
noncomputable section
namespace SAV.PV
open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X

/-- Homogeneous vanishing polynomials of a given degree. -/
def equationsAt (X : PV) (d : ℕ) : Submodule ℂ (MvPolynomial X.ι ℂ) :=
  homogeneousSubmodule X.ι ℂ d ⊓ LinearMap.ker X.ev.toLinearMap

theorem mem_equationsAt {X : PV} {d : ℕ} {P : MvPolynomial X.ι ℂ} :
    P ∈ X.equationsAt d ↔ P.IsHomogeneous d ∧ X.ev P = 0 := Iff.rfl

instance (X : PV) (d : ℕ) : Module.Finite ℂ (X.equationsAt d) :=
  by
    have : Module.Finite ℂ (homogeneousSubmodule X.ι ℂ d) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    exact Submodule.finiteDimensional_of_le inf_le_left

variable (X : PV) (d : ℕ)

private theorem exists_slice :
    ∃ s : Set (X.ι →₀ ℕ), ∀ f ∈ X.forms d,
      ∃! P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f ∧ ∀ i ∈ s, P.coeff i = 0 := by
  obtain ⟨p,e,he⟩ := exists_pivots
    (fun i => (lcoeff ℂ i).comp (X.equationsAt d).subtype)
    (fun Q hQ => Subtype.ext (MvPolynomial.ext _ _ fun i => (hQ i)))
  change ∀ Q i, e Q i = Q.val.coeff (p i) at he
  refine ⟨Set.range p, ?_⟩
  rintro _ ⟨R,hR,rfl⟩
  change R.IsHomogeneous d at hR
  let Q := e.symm (fun i => R.coeff (p i))
  have hQ := mem_equationsAt.mp Q.prop
  refine ⟨R - Q.val, ⟨hR.sub hQ.1, ?_, ?_⟩, ?_⟩
  · rw [map_sub, hQ.2, sub_zero]; rfl
  · rintro _ ⟨i,rfl⟩
    simp [coeff_sub, ← he, Q]
  · rintro P ⟨hP,hPR,hp⟩
    change X.ev P = X.ev R at hPR
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    let U : X.equationsAt d :=
      ⟨R-P, mem_equationsAt.mpr ⟨hR.sub hP, by rw [map_sub, hPR, sub_self]⟩⟩
    apply congrArg Subtype.val (show Q = U from ?_)
    apply e.injective
    funext i
    rw [he U]
    simp [Q, U, hp _ (Set.mem_range_self i)]

open Classical in
/-- A choice of polynomial representative. Defined by zero on inputs that are not forms. -/
@[no_expose] def poly (f : X → ℂ) : MvPolynomial X.ι ℂ :=
  if hf : f ∈ X.forms d then ((exists_slice X d).choose_spec f hf).choose else 0

variable {X d} {f f' : X → ℂ}

private theorem poly_spec (hf : f ∈ X.forms d) :
    (X.poly d f).IsHomogeneous d ∧ X.ev (X.poly d f) = f ∧
    ∀ i ∈ (exists_slice X d).choose, (X.poly d f).coeff i = 0 := by
  rw [poly, dif_pos hf]
  exact ((exists_slice X d).choose_spec f hf).choose_spec.1

private theorem poly_unique (hf : f ∈ X.forms d) (P : MvPolynomial X.ι ℂ)
    (hp : P.IsHomogeneous d) (he : X.ev P = f)
    (hz : ∀ i ∈ (exists_slice X d).choose, P.coeff i = 0) : X.poly d f = P :=
  ((exists_slice X d).choose_spec f hf).unique (poly_spec hf) ⟨hp,he,hz⟩

theorem poly_homogeneous (X : PV) (d : ℕ) (f : X → ℂ) : (X.poly d f).IsHomogeneous d := by
  by_cases hf : f ∈ X.forms d
  · exact (poly_spec hf).1
  · rw [poly, dif_neg hf]
    exact isHomogeneous_zero ..

theorem ev_poly (hf : f ∈ X.forms d) : X.ev (X.poly d f) = f := (poly_spec hf).2.1

theorem eval_poly (hf : f ∈ X.forms d) (x : X) :
    (X.poly d f).eval (X.coord x) = f x := by
  rw [← aeval_eq_eval]
  exact congrFun (ev_poly hf) x

theorem poly_add (hf : f ∈ X.forms d) (hf' : f' ∈ X.forms d) :
    X.poly d (f + f') = X.poly d f + X.poly d f' :=
  poly_unique (add_mem hf hf') _
    ((poly_spec hf).1.add (poly_spec hf').1)
    (by rw [map_add, ev_poly hf, ev_poly hf'])
    (fun i hi => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (poly_spec hf).2.2 _ hi, (poly_spec hf').2.2 _ hi, add_zero])

theorem poly_smul (hf : f ∈ X.forms d) (c : ℂ) :
    X.poly d (c • f) = c • X.poly d f :=
  poly_unique (Submodule.smul_mem _ _ hf) _
    ((homogeneousSubmodule X.ι ℂ d).smul_mem c (poly_spec hf).1)
    (by rw [map_smul, ev_poly hf])
    (fun i hi => by rw [coeff_smul, (poly_spec hf).2.2 _ hi, smul_zero])

/-- The linear lift on forms. -/
def polyLinear (X : PV) (d : ℕ) :
    X.forms d →ₗ[ℂ] MvPolynomial X.ι ℂ where
  toFun f := X.poly d f
  map_add' f f' := poly_add f.prop f'.prop
  map_smul' c f := poly_smul f.prop c

variable {g : AutC}

theorem Stable.poly_gal (hg : X.Stable g) (hf : f ∈ X.forms d) :
    X.poly d (X.gal g f) = (X.poly d f).map g.toRingHom :=
  poly_unique (hg.gal_mem hf) _
    ((poly_spec hf).1.map _)
    (by rw [← hg.gal_ev, ev_poly hf])
    (fun i hi => by rw [coeff_map, (poly_spec hf).2.2 _ hi, map_zero])

theorem Stable.poly_fixed (hg : X.Stable g) (hf : f ∈ X.forms d)
    (he : ∀ x, f (X.act g x) = g (f x)) :
    (X.poly d f).map g.toRingHom = X.poly d f := by
  rw [← hg.poly_gal hf, hg.gal_eq_iff.mpr he]

theorem Defined.poly_coeff {F : Amb} (h : X.Defined F) (hf : f ∈ X.forms d)
    (he : ∀ g, Fixes g F → ∀ x, f (X.act g x) = g (f x))
    (m : X.ι →₀ ℕ) : (X.poly d f).coeff m ∈ F := by
  refine mem_iff_fixed.mpr (fun g hg => ?_)
  change g.toRingHom _ = _
  rw [← coeff_map, (h hg).poly_fixed hf (he g hg)]

end SAV.PV
