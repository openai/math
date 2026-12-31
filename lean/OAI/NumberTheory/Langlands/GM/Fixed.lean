module

public import OAI.NumberTheory.Langlands.GM.Stable
public import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Fixed fields
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM
variable {R k l : Type} [CommRing R] [Field k] [Field l]
  [IsAlgClosed k] [IsAlgClosed l]

private theorem extend [Algebra R k] [Algebra R l]
    {ι τ : Type} {v : ι → k} {w : τ → l}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)
    (e : ι ≃ τ) (σ : R ≃+* R) :
    ∃ s : k ≃+* l, ∀ x, s (algebraMap R k x) = algebraMap R l (σ x) := by
  let A := Algebra.adjoin R (Set.range v)
  let B := Algebra.adjoin R (Set.range w)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let f := hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)
  let g := hw.1.aevalEquiv
  let h : A ≃+* B := (f.toRingEquiv.trans (MvPolynomial.mapEquiv τ σ)).trans g.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv k l h, fun x => ?_⟩
  have eq : h (algebraMap R A x) = algebraMap R B (σ x) := by
    change g (MvPolynomial.map σ.toRingHom (f _)) = _
    rw [f.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    exact g.commutes _
  rw [IsScalarTower.algebraMap_apply R A k, IsAlgClosure.equivOfEquiv_algebraMap,
    eq, ← IsScalarTower.algebraMap_apply]

theorem extendAuto [Algebra R k] [FaithfulSMul R k] (σ : R ≃+* R) :
    ∃ s : k ≃+* k, ∀ x, s (algebraMap R k x) = algebraMap R k (σ x) := by
  obtain ⟨_,hv⟩ := exists_isTranscendenceBasis R k
  exact extend hv hv (Equiv.refl _) σ

open Cardinal in
theorem equiv_over_countable [Algebra R k] [FaithfulSMul R k]
    [Algebra R l] [FaithfulSMul R l] [Nontrivial R] [Countable R] [Uncountable k]
    (h : #k = #l) : Nonempty (k ≃ₐ[R] l) := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis R k
  obtain ⟨w,hw⟩ := exists_isTranscendenceBasis R l
  have hk : ℵ₀ < #k := aleph0_lt_mk ..
  obtain ⟨e⟩ := Cardinal.eq.mp (show #v = #w by
    rwa [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
           hv mk_le_aleph0 hk,
         ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
           hw mk_le_aleph0 (h ▸ hk)])
  obtain ⟨s,hs⟩ := extend hv hw e (.refl _)
  exact ⟨{ s with commutes' := hs }⟩

open Polynomial

/-- Fixed by all automorphisms implies rational (even in a transcendental extension). -/
theorem mem_of_fix [CharZero k] {E : Subfield k} {x : k}
    (h : ∀ s, Fixes E s → s x = x) : x ∈ E := by
  have lift (A : Type) [CommRing A] [Algebra E A] [Algebra A k]
      [IsScalarTower E A k] [FaithfulSMul A k]
      (t : A ≃ₐ[E] A) {b : A} (hb : algebraMap A k b = x) : t b = b := by
    obtain ⟨s,hs⟩ := extendAuto (k := k) t.toRingEquiv
    have fix : Fixes E s := by
      intro y hy
      change s (algebraMap E k ⟨y,hy⟩) = algebraMap E k ⟨y,hy⟩
      rw [IsScalarTower.algebraMap_apply E A k, hs]
      exact congrArg _ (t.commutes _)
    apply FaithfulSMul.algebraMap_injective A k
    exact (hs b).symm.trans (hb.symm ▸ h s fix)
  have hx : IsAlgebraic E x := by
    by_contra ht
    let A := Algebra.adjoin E ({x} : Set k)
    let f : E[X] ≃ₐ[E] A := algEquivOfTranscendental E x ht
    let g : E[X] ≃ₐ[E] E[X] := AlgEquiv.ofAlgHom (aeval (X+1)) (aeval (X-1))
      (by ext; simp) (by ext; simp)
    have hg : g X = X+1 := aeval_X _
    have hX : algebraMap A k (f X) = x := congrArg Subtype.val
      (algEquivOfTranscendental_apply_X E x ht)
    have z := lift A (f.symm.trans (g.trans f)) hX
    simp [hg] at z
  let A := algebraicClosure E k
  have : IsGalois E A := ⟨⟩
  let a : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have ha : algebraMap A k a = x := rfl
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) a).mpr
    fun t => lift _ t ha
  rw [← ha, ← hy, ← IsScalarTower.algebraMap_apply]
  exact y.property

variable [CharZero k] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  {G : Subgroup (Gl n k)} {E : Subfield k}

theorem over_of_fix {x : Gl n k} (h : ∀ σ, Fixes E σ → glCongr σ x = x) : Over E x :=
  fun i j => mem_of_fix fun σ hσ =>
    congrArg (fun y : Gl _ _ => y.val i j) (h σ hσ)

theorem Realizes.mem {V : FRep k G} {b : Module.Basis ι k V}
    (h : Realizes E V b) {x : G} (hx : Over E x.val) (i j : ι) :
    V.toMatrix b x i j ∈ E :=
  mem_of_fix fun σ hσ => Matrix.ext_iff.mpr (h σ hσ x x (hσ.gl hx)) i j

end OAI.NumberTheory.Langlands.GM
