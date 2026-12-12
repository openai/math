module

public import OAI.NumberTheory.Transcendence.MixedTate.MZVField
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Polynomial
public import OAI.NumberTheory.Transcendence.Shared.LinearDisjoint
import OAI.NumberTheory.Transcendence.Shared.TatePi
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# MZVs over the short field

Over the short field of any geometric class containing a family
of triangular matrices with nearest-neighbor entries in k(π) and
with period field containing the MZVs. Uses the polynomiality
lemma to get linear disjointness over k(π), then the Hoffman and
free generators theorems over k.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Hoffman Groups

variable {F : IntermediateField qbar ℂ}

namespace MZVOver

private lemma mul_inj_iff {k E : Type} [Field k] [Field E] [Algebra k E] (F : IntermediateField k E)
    {U : Submodule k E} {ι : Type*} (x : ι → U) :
    Function.Injective (F.toSubmodule.mulRightMap x) ↔
      LinearIndependent F (fun i => (x i : E)) := by
  have e : (F.toSubmodule.mulRightMap x : (ι →₀ F) → E) =
      Finsupp.linearCombination F (fun i => (x i : E)) := by
    funext m
    rw [Submodule.mulRightMap_apply, Finsupp.linearCombination_apply]
    rfl
  rw [e]
  rfl

private lemma transfer {k E : Type} [Field k] [Field E] [Algebra k E] {F : IntermediateField k E}
    {ι κ : Type*} {x : ι → E} {y : κ → E}
    (hx : LinearIndependent F x) (hy : LinearIndependent k y)
    (h : ∀ j, y j ∈ Submodule.span k (Set.range x)) :
    LinearIndependent F y := by
  let U := Submodule.span k (Set.range x)
  let b := Module.Basis.span (show LinearIndependent k x from
    hx.restrict_scalars (by simpa [Algebra.smul_def] using (algebraMap k F).injective))
  have hld : F.toSubmodule.LinearDisjoint U := by
    apply Submodule.LinearDisjoint.of_basis_right' _ _ b
    rw [mul_inj_iff]
    simpa [b]
  let z : κ → U := fun j => ⟨_,h j⟩
  have hz : LinearIndependent k z := LinearIndependent.of_comp U.subtype hy
  have he := hld.linearIndependent_right_of_flat hz
  exact (mul_inj_iff F z).mp ((LinearMap.ker_eq_bot (M := κ →₀ F.toSubmodule)
    (R := k) (f := F.toSubmodule.mulRightMap z)).mp he)

theorem independent_weight (hb : HoffmanBasis) (hg : FreeGenerators)
    (ha : AlgebraicIndependent F genS) (hp : (Real.pi : ℂ) ^ 2 ∈ F) (n : ℕ) :
    LinearIndependent F (fun w : {v // Hoffman.weight v = n} => hoffman w.val) := by
  let D := {d : Option (ℕ ⊕ Multi) →₀ ℕ | d.sum (fun i k => generatorsWeight i * k) = n}
  have hn (d : D) : 2 * d.val none +
      d.val.some.sum (fun i k => generatorsWeight (some i) * k) = n := by
    have h : d.val.sum (fun i k => generatorsWeight i * k) = n := d.prop
    rw [Finsupp.sum_option_index _ _ (by simp) (by simp [mul_add])] at h
    exact h
  have hi : Function.Injective (fun d : D => d.val.some) := by
    intro d e h
    have hd := hn d
    dsimp only at h
    rw [h] at hd
    exact Subtype.ext (Finsupp.ext (Option.rec
      (by have := hn e; omega) (fun i => DFunLike.congr_fun h i)))
  let c : (↥F)ˣ := Units.mk0 ⟨_,hp⟩ (Subtype.coe_ne_coe.mp (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hd : LinearIndependent F
      (fun d : D => d.val.prod (fun i k => generators i ^ k)) := by
    convert! ((algebraicIndependent_iff_monomials.mp ha).comp _ hi).units_smul
      (fun d => c ^ d.val none) using 1
    funext d
    rw [Finsupp.prod_option_index _ _ (by simp) (by simp [pow_add])]
    rfl
  apply transfer hd (hb.2.1.comp _ Subtype.val_injective)
  intro w
  have he := hg.2.2.2 n
  rw [Set.image_eq_range] at he
  rw [← he, (hb.2.2.2 n).1]
  exact Submodule.subset_span ⟨_,w.prop,rfl⟩

theorem mzvField_eq (hg : FreeGenerators) :
    mzvField = IntermediateField.adjoin qbar {(Real.pi : ℂ)^2} ⊔
      IntermediateField.adjoin qbar (Set.range genS) := by
  apply eq_of_forall_ge_iff
  intro F
  rw [mzvField_le_iff_algebra, hg.2.2.1, Algebra.adjoin_le_iff, sup_le_iff,
    IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, Set.range_subset_iff]
  exact ⟨fun h => ⟨h none,fun i => h (some i)⟩, fun h => Option.rec h.1 h.2⟩

theorem genS_mem (hg : FreeGenerators) (i) : genS i ∈ mzvField :=
  IntermediateField.adjoin_le_iff.mp
    (show IntermediateField.adjoin qbar (Set.range genS) ≤ mzvField by
      rw [mzvField_eq hg]; exact le_sup_right) (Set.mem_range_self _)

theorem linearDisjoint (hg : FreeGenerators) (hp : (Real.pi : ℂ)^2 ∈ F)
    (ha : AlgebraicIndependent F genS) :
    IntermediateField.LinearDisjointOver (IntermediateField.adjoin qbar {(Real.pi : ℂ)^2})
      mzvField F := by
  rw [mzvField_eq hg]
  exact (.symm (.of_polynomial (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr hp)) ha))

theorem of_ai (hb : HoffmanBasis) (hg : FreeGenerators) (hp : (Real.pi : ℂ)^2 ∈ F)
    (ha : AlgebraicIndependent F genS) : MZVOver F where
  odd := ha.comp Sum.inl Sum.inl_injective
  weight := independent_weight hb hg ha hp
  independent := ha
  intersection := (linearDisjoint hg hp ha).inf_eq

abbrev piField := IntermediateField.adjoin qbar {(Real.pi : ℂ)}

lemma pi_mem : (Real.pi : ℂ) ∈ piField := IntermediateField.subset_adjoin _ _ rfl

theorem independent_pi (hg : FreeGenerators) :
    AlgebraicIndependent piField genS := by
  obtain ⟨h,hs⟩ := (AlgebraicIndependent.option_iff (x := genS) (a := (Real.pi : ℂ)^2)
    (R := qbar)).mp (by convert! hg.2.1 using 1; ext (_|_) <;> rfl)
  have ha := (AlgebraicIndependent.option_iff (x := genS) (a := (Real.pi : ℂ))).mpr
    ⟨h,fun h' => hs (h'.pow _)⟩
  let i := Sum.elim (@some (ℕ ⊕ Multi)) (fun _ : Unit => none)
  have hi : Function.Injective i := by
    rintro (a|_) (b|_) <;> simp [i]
  have he : AlgebraicIndependent qbar (Sum.elim genS (fun _ : Unit => (Real.pi : ℂ))) := by
    convert! ha.comp i hi using 1
    ext (_|_) <;> rfl
  unfold piField
  rw [IntermediateField.algebraicIndependent_adjoin_iff]
  rw [← show Set.range (fun _ : Unit => (Real.pi : ℂ)) = _ from Set.range_const]
  exact (AlgebraicIndependent.sumElim_iff.mp he).2

theorem of_disjoint (hb : HoffmanBasis) (hg : FreeGenerators)
    {L : IntermediateField qbar ℂ} (hl : mzvField ≤ L)
    (hd : IntermediateField.LinearDisjointOver piField F L) : MZVOver F :=
  of_ai hb hg (pow_mem (hd.le_left pi_mem) _)
    (hd.symm.algebraicIndependent_left (independent_pi hg) (fun i => hl (genS_mem hg i)))

/-- Paths for which the period field contains all multiple zeta values. -/
def Contains (P : TMatrix.Family) : Prop :=
  ∀ K : IntermediateField qbar ℂ, tatePeriod ∈ K →
    (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃p : TMatrix n⦄, P p → matrixField qbar p.P ≤ K) →
    mzvField ≤ K

theorem of_paths (hb : HoffmanBasis) (hg : FreeGenerators)
    {g : RSys.Pred qbar HT} (gen : g.IsHGeneric id)
    (hs : F ≤ shortField g) (ht : tatePeriod ∈ F)
    {P : TMatrix.Family} (hp : P.Within g) (had : P.HasAdj piField)
    (hc : Contains P) : MZVOver F := by
  obtain ⟨ι,x,hx,hi⟩ := hp.exists_generators gen
  have hl : piField ≤ F := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ((tatePeriod_mem_iff_pi F).mp ht))
  refine of_disjoint hb hg ?_
    ((IntermediateField.LinearDisjointOver.of_polynomial (hl.trans hs) hi).mono_left hl hs)
  have hk : piField ≤ piField ⊔ IntermediateField.adjoin qbar (Set.range x) := le_sup_left
  have htk := hk ((tatePeriod_mem_iff_pi _).mpr pi_mem)
  exact hc _ htk (fun _ _ _ _ hp => hx.matrixField_le _ htk
    (fun _ _ _ _ he i j hij => hk (had he i j hij))
    (fun i => IntermediateField.adjoin_le_iff.mp le_sup_right (Set.mem_range_self i)) hp)

end MZVOver
end OAI.NumberTheory.Transcendence.MixedTate
