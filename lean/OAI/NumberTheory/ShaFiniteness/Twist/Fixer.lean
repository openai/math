module

public import OAI.NumberTheory.ShaFiniteness.Green.Number
public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
public import Mathlib.GroupTheory.Index
public import OAI.NumberTheory.RankCircuits.EC.Extend
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Galois correspondence for open subgroups in the ambient-field convention
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Module

section
variable {G X : Type*} [Group G]

lemma index_of_surjective (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩ := hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

end

/-- Fixing subgroup. -/
def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' := Fixes.one _
  mul_mem' := Fixes.mul
  inv_mem' := Fixes.inv

variable {K L : Amb} {g h : AutC}

lemma mem_fixer : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma fixer_bot : fixer ⊥ = ⊤ :=
  top_unique fun _ _ => fixes_bot _

lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

/-- Restriction to a subfield. -/
def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]

open Cardinal in
theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    have := countable_alg K
    obtain ⟨g,hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

instance (K : Amb) [NumberField K] : (fixer K).FiniteIndex :=
  ⟨by rw [index_fixer]; exact finrank_pos.ne'⟩

open Polynomial

/-- Monic polynomial with given simple roots. -/
def rootsPoly (S : Finset ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C x)

lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC}
    (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => ?_)
  simp

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg

lemma invariants_le {H : Subgroup AutC} (h : fixer K ≤ H) : invariants H ≤ K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))

/-- Recovery of an open subgroup. -/
lemma fixer_invariants (H : Subgroup AutC) (K : Amb) [NumberField K]
    (h : fixer K ≤ H) : fixer (invariants H) = H := by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    have := countable_alg K
    obtain ⟨e,h⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩

end OAI.NumberTheory.ShaFiniteness
