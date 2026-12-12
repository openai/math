module

public import Mathlib.RingTheory.RingHom.Etale

/-! # Ring predicates for descent

We work throughout with rings in `Type`, since the site used in DA has
small objects. This also simplifies some formulations by universal
properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.BG

open Function

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S}

/-- Localization map restricting to a basic open. -/
abbrev toD (a : R) : R →+* Localization.Away a := algebraMap R _

theorem toD_unit (a : R) : IsUnit (toD a a) := IsLocalization.Away.algebraMap_isUnit a

theorem et_id (R : Type) [CommRing R] : (RingHom.id R).Etale :=
  .of_bijective bijective_id

theorem toD_et (a : R) : (toD a).Etale :=
  RingHom.etale_algebraMap.mpr inferInstance

theorem et_trans {g : S →+* T} (h : f.Etale) (k : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition _ _ h k

theorem et_cancel {g : S →+* T} (h : f.Etale) (k : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars R S T

variable {a : R}

theorem viaD (h : IsUnit (f a)) : ∃ g, RingHom.comp g (toD a) = f :=
  ⟨IsLocalization.Away.lift a h, RingHom.ext (IsLocalization.Away.lift_eq a h)⟩

theorem viaD_ext {g h : Localization.Away a →+* T}
    (e : g.comp (toD a) = h.comp (toD a)) : g = h :=
  IsLocalization.ringHom_ext (.powers a) e

/-- Nis neighbourhood: étale and iso mod one element. -/
structure Nis (a : R) (f : R →+* S) : Prop where
  et : f.Etale
  lift {T : Type} [CommRing T] (g : R →+* T) (h : g a = 0) : ∃! l : S →+* T, l.comp f = g

theorem Nis.shared (n : Nis a f) :
    ∃ (Q : Type) (_ : CommRing Q) (γ : S →+* Q),
      Surjective γ ∧ RingHom.ker γ = Ideal.span {f a} ∧
      Surjective (γ.comp f) ∧ RingHom.ker (γ.comp f) = Ideal.span {a} := by
  let p := Ideal.Quotient.mk (Ideal.span {a})
  have z : p a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨γ, e⟩ := (n.lift p z).exists
  have surj : Surjective (γ.comp f) := e.symm ▸ Ideal.Quotient.mk_surjective
  refine ⟨_, inferInstance, γ, fun y => ?_, ?_, surj, by rw [e]; exact Ideal.mk_ker⟩
  · obtain ⟨x, hx⟩ := surj y; exact ⟨_, hx⟩
  apply le_antisymm
  · let q := Ideal.Quotient.mk (Ideal.span {f a})
    have w : (q.comp f) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have le : Ideal.span {a} ≤ RingHom.ker (q.comp f) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr w)
    let i := Ideal.Quotient.lift _ (q.comp f) (fun _ m => le m)
    have h : i.comp γ = q :=
      (n.lift _ w).unique (by rw [RingHom.comp_assoc, e]; rfl) rfl
    intro x hx
    have : q x = 0 := by rw [← h, RingHom.comp_apply, show γ x = 0 from hx, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change (γ.comp f) a = 0
    rw [e]; exact z

variable {I : Type}

open scoped TensorProduct

/-- Finite free split tensor algebra. -/
structure FreeSplit (R : Type) [CommRing R] [Algebra R S] (σ : I → S →+* S) : Prop where
  free : Module.Free R S
  finite : Module.Finite R S
  split : ∃ e : S ⊗[R] S ≃ₐ[S] (I → S), ∀ a b i, e (a ⊗ₜ b) i = a * σ i b

/-- Affine Galois-cover predicate. Use with I finite nonempty. -/
structure Gal (f : R →+* S) (σ : I → S →+* S) : Prop where
  et : f.Etale
  inj : Injective f
  base (i : I) : (σ i).comp f = f
  perm (i : I) : ∃ e : Equiv.Perm I, ∀ j, (σ i).comp (σ j) = σ (e j)
  freeSplit : letI := f.toAlgebra; FreeSplit R σ

theorem Gal.freeSplitAlg [Algebra R S] {σ : I → S →+* S} (g : Gal (algebraMap R S) σ) :
    FreeSplit R σ := by
  have h : @FreeSplit S _ I R _ (algebraMap R S).toAlgebra σ := g.freeSplit
  rwa [toAlgebra_algebraMap] at h

private theorem unit_single [Fintype I] [DecidableEq I] [IsLocalRing T]
    (g : (I → S) →+* T) : ∃ i, IsUnit (g (Pi.single i 1)) := by
  by_contra! ne
  have u : ∑ i : I, (Pi.single i 1 : I → S) = 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have z : ∑ i : I, g (Pi.single i 1) ∈ IsLocalRing.maximalIdeal T :=
    Submodule.sum_mem _ (fun i _ => ne i)
  rw [← map_sum, u, map_one] at z
  exact z isUnit_one

variable {σ : I → S →+* S}

theorem Gal.transitive [Finite I] [IsLocalRing T] (g : Gal f σ)
    (u v : S →+* T) (h : u.comp f = v.comp f) :
    ∃! i, u.comp (σ i) = v := by
  classical
  let := Fintype.ofFinite I
  let := f.toAlgebra
  obtain ⟨e, he⟩ := g.freeSplit.split
  let := (u.comp f).toAlgebra
  let L : S ⊗[R] S →ₐ[R] T :=
    Algebra.TensorProduct.lift ⟨u, fun _ => rfl⟩
      ⟨v, fun a => RingHom.congr_fun h.symm a⟩ (fun _ _ => Commute.all ..)
  have l (x y : S) : L (x ⊗ₜ y) = u x * v y := Algebra.TensorProduct.lift_tmul ..
  obtain ⟨i, hi⟩ := unit_single (L.toRingHom.comp e.symm.toRingHom)
  let δ := e.symm (Pi.single i 1)
  change IsUnit (L δ) at hi
  refine ⟨i, RingHom.ext fun x => ?_, fun j hj => ?_⟩
  · have eq : δ * (σ i x ⊗ₜ 1) = δ * (1 ⊗ₜ x) := by
      apply e.injective
      rw [map_mul, map_mul, show e δ = _ from e.apply_symm_apply _]
      funext j
      rw [Pi.mul_apply, Pi.mul_apply, Pi.single_apply, he, he]
      split
      · subst j; rw [map_one, one_mul (σ i x), mul_one]
      · rw [zero_mul, zero_mul]
    apply_fun L at eq
    rw [map_mul, map_mul, l, l, map_one, map_one, one_mul, mul_one] at eq
    exact hi.mul_right_inj.mp eq
  · have k (z : S ⊗[R] S) : L z = u (e z j) := by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        rw [l, he, map_mul, ← RingHom.comp_apply, hj]
      | add _ _ r s =>
        rw [map_add, map_add, Pi.add_apply, map_add, r, s]
    by_contra ne
    have z := k δ
    rw [show e δ = _ from e.apply_symm_apply _, Pi.single_eq_of_ne ne, map_zero] at z
    exact hi.ne_zero z

end OAI.NumberTheory.Transcendence.MixedTate.BG
