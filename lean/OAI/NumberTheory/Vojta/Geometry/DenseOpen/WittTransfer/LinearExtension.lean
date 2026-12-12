module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.PolynomialExtension
public import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extending probes

Suppose A → B already has a family of probes, and we have inclusions
of A and B in fields K and F respectively, with K = Frac(A) mapping
compatibly into F. Then K → F has a family of probes with control on
the B-span of a finite subset of F.

This uses some standard facts on modules over domains:
* Finite torsion-free modules inject into finite free modules (scale to a
  submodule spanned by a linearly independent family).
* The fraction field is injective as a module over the domain (Baer).

We also prove a lemma to pass probes K → F to probes G → F for G a finite
extension of K inside F.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth


open Module in
/-- Finite separating dual family. The argument is the scaling idea also
used in mathlib `Module.basisOfFiniteTypeTorsionFree`. -/
theorem finite_dual (B M : Type) [CommRing B] [IsDomain B] [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.IsTorsionFree B M] :
    ∃ s : Set (M →ₗ[B] B), s.Finite ∧ ∀ x : M, x ≠ 0 → ∃ φ ∈ s, φ x ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank B M))
  let W := Submodule.span B (Set.range f)
  have ht : IsTorsion B (M ⧸ W) := by
    apply finrank_eq_zero_iff_isTorsion.mp
    simpa [W, finrank_span_eq_card hf] using W.finrank_quotient_add_finrank
  obtain ⟨d, haw, hd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  let e : M →ₗ[B] W := (LinearMap.lsmul B M d).codRestrict W fun x =>
    (Submodule.Quotient.mk_eq_zero W).mp (Submodule.mem_annihilator.mp haw (W.mkQ x) trivial)
  let basis : Basis _ B W := Basis.span hf
  refine ⟨Set.range (fun i => (basis.coord i).comp e), Set.finite_range _, fun x hx => ?_⟩
  by_contra! hc
  have he : e x = 0 := basis.ext_elem fun i => by rw [map_zero]; exact hc _ ⟨i, rfl⟩
  exact smul_ne_zero (nonZeroDivisors.ne_zero hd) hx (congrArg Subtype.val he)

theorem field_injective {A K : Type} [CommRing A] [Field K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) : Module.Injective A K := by
  apply Module.Baer.injective
  intro I g
  by_cases hz : ∀ x : I, x = 0
  · exact ⟨0, fun x hx => by rw [hz ⟨x, hx⟩, map_zero]; rfl⟩
  obtain ⟨y, hy⟩ := not_forall.mp hz
  refine ⟨LinearMap.toSpanSingleton A K (g y / algebraMap A K y), fun x hx => ?_⟩
  have hn : algebraMap A K y ≠ 0 := (map_ne_zero_iff _ h).mpr (fun he => hy (Subtype.ext he))
  rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, ← mul_div_assoc, div_eq_iff hn,
    mul_comm _ (algebraMap A K y), ← Algebra.smul_def, ← Algebra.smul_def,
    ← map_smul, ← map_smul]
  congr 1
  exact Subtype.ext (mul_comm _ _)

theorem sep_extend {A K F : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [Module.Injective A K] [AddCommGroup F] [Module A F] [Module.IsTorsionFree A F]
    (W : Submodule A F) (P : (W →ₗ[A] K) → Prop) (h0 : P 0)
    (h : ∀ y : W, y ≠ 0 → ∃ f, P f ∧ f y ≠ 0)
    (x : F) (hx : x ≠ 0) :
    ∃ g : F →ₗ[A] K, P (g.comp W.subtype) ∧ g x ≠ 0 := by
  by_cases he : ∃ a : A, a ≠ 0 ∧ a • x ∈ W
  · obtain ⟨a, ha, haw⟩ := he
    obtain ⟨f, hf, hf'⟩ := h ⟨_, haw⟩ (fun hy => smul_ne_zero ha hx (congrArg Subtype.val hy))
    obtain ⟨g, hg⟩ := Module.Injective.out W.subtype W.subtype_injective f
    refine ⟨g, ?_, fun he => hf' ?_⟩
    · rwa [show g.comp W.subtype = f from LinearMap.ext hg]
    · rw [← hg]
      change g (a • x) = 0
      rw [map_smul, he, smul_zero]
  · let j := LinearMap.toSpanSingleton A _ (W.mkQ x)
    have hj : Function.Injective j := by
      apply (injective_iff_map_eq_zero j).mpr
      intro a ha
      rw [show j a = a • W.mkQ x from rfl, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at ha
      by_contra hn
      exact he ⟨a, hn, ha⟩
    obtain ⟨g, hg⟩ := Module.Injective.out j hj (Algebra.linearMap A K)
    refine ⟨g.comp W.mkQ, ?_, ?_⟩
    · have he' : W.mkQ.comp W.subtype = 0 :=
        LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero W).mpr y.property
      simpa [LinearMap.comp_assoc, he']
    · have : g (W.mkQ x) = 1 := by simpa [j] using hg 1
      exact this.symm ▸ one_ne_zero

theorem probes_of_good {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (Good : (S →+ R) → Prop)
    (h : ∀ x : S, x ≠ 0 → ∃ φ : S →ₗ[R] R, Good φ.toAddMonoidHom ∧ φ x ≠ 0) :
    ∃ P : Probes (algebraMap R S), ∀ φ ∈ P.maps, Good φ := by
  refine ⟨{ maps := {φ | Good φ ∧ ∀ a x, φ (algebraMap R S a * x) = a * φ x}
            linear := fun _ h => h.2
            sep := ?_ },
          fun _ h => h.1⟩
  intro x hx
  obtain ⟨φ, hg, hx⟩ := h x hx
  exact ⟨φ.toAddMonoidHom, ⟨hg, fun a y => by rw [← Algebra.smul_def]; exact φ.map_smul a y⟩, hx⟩

theorem probes_field (K F : Type) [Field K] [Field F] (e : K →+* F) :
    Nonempty (Probes e) := by
  let := e.toAlgebra
  obtain ⟨P, _⟩ := probes_of_good (R := K) (S := F) (fun _ => True) (by
    intro x hx
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
    exact ⟨φ, trivial, by rw [hφ]; exact one_ne_zero⟩)
  exact ⟨P⟩

/-- Lift probes on A → B to probes on K → F, controlling values on
multiples of specified elements of F by arbitrary elements of B. -/
theorem lift_probes
    {A B K F : Type} [CommRing A] [IsDomain A] [CommRing B] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K]
    {i : A →+* B} (P : Probes i)
    (j : K →+* F) (k : B →+* F)
    (hk : Function.Injective k) (h : ∀ a, j (algebraMap A K a) = k (i a))
    {ι : Type} [Finite ι] (x : ι → F) :
    ∃ (P' : Probes j) (s : Set B), s.Finite ∧
      ∀ ψ ∈ P'.maps, ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps,
        ψ (k b * x l) = algebraMap A K (φ (b * c)) := by
  have : IsDomain B := Function.Injective.isDomain k hk
  let := i.toAlgebra
  let := j.toAlgebra
  let := k.toAlgebra
  let := (j.comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K F := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A B F := .of_algebraMap_eq h
  have hi := IsFractionRing.injective A K
  have : Module.IsTorsionFree A F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (j.injective.comp hi)
  have : Module.IsTorsionFree B F := Module.isTorsionFree_iff_algebraMap_injective.mpr hk
  have : Module.Injective A K := field_injective hi
  -- The B-span is finite, torsion-free, so linear forms separate.
  let W := Submodule.span B (Set.range x)
  let v (l : ι) : W := ⟨x l, Submodule.subset_span (Set.mem_range_self _)⟩
  have : Module.Finite B W := Module.Finite.span_of_finite B (Set.finite_range _)
  obtain ⟨t, ht, hsep⟩ := finite_dual B W
  have : Finite t := ht
  let s := insert 0 (Set.range (fun p : t × ι => p.1.val (v p.2)))
  -- On W we ask for control by coefficients in s.
  let Good (f : W →ₗ[A] K) :=
    ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps, f (b • v l) = algebraMap A K (φ (b * c))
  have h0 : Good 0 := by
    obtain ⟨φ, hφ, _⟩ := P.sep one_ne_zero
    exact fun _ _ => ⟨0, Set.mem_insert .., φ, hφ, by simp⟩
  have hgood (y : W) (hy : y ≠ 0) : ∃ f, Good f ∧ f y ≠ 0 := by
    obtain ⟨d, hd, hy⟩ := hsep y hy
    obtain ⟨φ, hφ, hy⟩ := P.sep hy
    let e : B →ₗ[A] A := { φ with
      map_smul' := fun a b => by rw [Algebra.smul_def]; exact P.linear φ hφ a b }
    refine ⟨(Algebra.linearMap A K).comp (e.comp (d.restrictScalars A)), ?_,
      (map_ne_zero_iff _ hi).mpr hy⟩
    intro l b
    refine ⟨d (v l), Or.inr ⟨⟨⟨d, hd⟩, l⟩, rfl⟩, φ, hφ, ?_⟩
    change algebraMap A K (φ (d (b • v l))) = _
    rw [map_smul, smul_eq_mul]
  let Good' (ψ : F →+ K) :=
    ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps,
      ψ (k b * x l) = algebraMap A K (φ (b * c))
  obtain ⟨P', hP'⟩ := probes_of_good Good' (by
    intro y hy
    obtain ⟨g, hg, hgy⟩ :=
      sep_extend (W.restrictScalars A) Good h0 hgood y hy
    refine ⟨g.extendScalarsOfIsLocalization (nonZeroDivisors A) K, fun l b => ?_, hgy⟩
    exact hg l b)
  exact ⟨P', s, (Set.finite_range _).insert _, hP'⟩

/-- Curry probes through a finite extension. The formula also describes their
control in terms of the original probes and a finite list of constants. -/
theorem curry_probes {K G F ι : Type} [Field K] [Field G] [Field F] [Algebra K G]
    [Fintype ι] (e : Module.Basis ι K G)
    (i : G →+* F) (P : Probes (i.comp (algebraMap K G))) :
    ∃ (d : ι → G) (P' : Probes i), ∀ ψ ∈ P'.maps, ∃ φ ∈ P.maps, ∀ x,
      ψ x = ∑ l, φ (i (e l) * x) • d l := by
  have := Module.Finite.of_basis e
  -- Choose any functional nonzero at 1; this induces a perfect pairing.
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := G))
  let f : G →ₗ[K] Module.Dual K G := (LinearMap.mul K G).compr₂ t
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hx'
    have h : t (x*x⁻¹) = 0 := DFunLike.congr_fun hx x⁻¹
    rw [mul_inv_cancel₀ hx', ht] at h
    exact one_ne_zero h
  let u := f.linearEquivOfInjective hf Subspace.dual_finrank_eq.symm
  have hu (x y) : u x y = t (x*y) := rfl
  refine ⟨fun l => u.symm (e.coord l), ?_⟩
  let := i.toAlgebra
  apply probes_of_good
  intro x hx
  obtain ⟨φ, hφ, hx⟩ := P.sep hx
  let g (y : F) : Module.Dual K G :=
    { toFun := fun a => φ (i a * y)
      map_add' := by intros; rw [map_add, add_mul, map_add]
      map_smul' := by
        intro b a
        rw [Algebra.smul_def, map_mul i, mul_assoc]
        exact P.linear φ hφ b _ }
  let p (y : F) := u.symm (g y)
  have hp (y a) : u (p y) a = φ (i a * y) :=
    DFunLike.congr_fun (u.apply_symm_apply (g y)) a
  have hadd (y z : F) : p (y+z) = p y + p z := by
    apply u.injective
    ext a
    rw [hp, map_add, LinearMap.add_apply, hp, hp, mul_add, map_add]
  have hsmul (a : G) (y : F) : p (a • y) = a • p y := by
    apply u.injective
    ext b
    rw [hp, hu, smul_eq_mul, mul_comm a, mul_assoc, mul_comm a b, ← hu, hp, map_mul i, mul_assoc]
    rfl
  refine ⟨{ toFun := p, map_add' := hadd, map_smul' := hsmul }, ⟨φ, hφ, ?_⟩, ?_⟩
  · intro y
    have h := congrArg u.symm (e.sum_dual_apply_smul_coord (g y))
    simp only [map_sum, map_smul] at h
    exact h.symm
  · intro (he : p x = 0)
    have h := hp x 1
    rw [he, map_zero, LinearMap.zero_apply, map_one, one_mul] at h
    exact hx h.symm

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
