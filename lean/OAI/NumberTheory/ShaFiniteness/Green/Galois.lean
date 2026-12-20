module
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Cardinal IntermediateField

-- Adapted from OAI.NumberTheory.RankCircuits.EC.extend_pair_inj; compare relative
-- transcendence degrees instead of absolute cardinalities.
private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable {K : Amb}

/-- Conjugacy, over an arbitrary base. -/
lemma extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g,hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)

-- Also useful to detect algebraicity by orbit finiteness.
open Polynomial in
lemma extendTrans {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g,hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z+n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n ∈ s
  have hn : IsAlgebraic K (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩ := extendTrans hz (z' := z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g,hg,hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

/-- Invariants; no closure assumption needed. -/
def invariants (s : Set AutC) : Amb where
  carrier := {x | ∀ g ∈ s, g x = x}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  inv_mem' _ hx g hg := by rw [map_inv₀, hx g hg]
  algebraMap_mem' x g _ := by simp

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, SetLike.le_def, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg,hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul (hg : Fixes g K) (hh : Fixes h K) : Fixes (g*h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

lemma exists_rat_of_fixed {z : ℂ} (h : ∀ g : AutC, g z = z) :
    ∃ q : ℚ, ↑q = z :=
  mem_iff_fixed (K := ⊥) |>.mpr fun g _ => h g

end OAI.NumberTheory.ShaFiniteness
