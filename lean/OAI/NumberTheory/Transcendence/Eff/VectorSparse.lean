module

public import OAI.NumberTheory.Transcendence.Eff.VectorMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Sparse sums

Some basic operations on `ι →₀ M`. In particular, effective pointwise
evaluation, linear combinations and change of source.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Function

variable {ι : Type*} {M : Type*} [AddCommMonoid M]

local macro "SPARSE " ι:ident M:ident ", " b:term : term =>
  `(ALL ($ι:ident : Type*) ($M:ident : Type*) [AddCommMonoid $M] [ERep $ι] [ERep $M], $b)

theorem sparseSum_surjective : Surjective (sparseSum (ι := ι) (R := M)) := by
  classical
  intro x
  refine ⟨x.support.toList.map fun i => (i, x i), ?_⟩
  simp [sparseSum]
  exact x.sum_single

@[effect] theorem sparse :
    Can (SPARSE ι M, getE (sparseSum (ι := ι) (R := M))) := by
  eff_intro' ι M l
  eff_use l
  · eff
  · rfl

@[effect] theorem sparse_enum :
    Can (SPARSE ι M, enumerate ι ⟶ₑ enumerate M ⟶ₑ enumerate (ι →₀ M)) := by
  eff_intro' ι M
  eff_enum sparseSum
  · exact sparseSum_surjective
  · eff
  · eff

@[effect] theorem sparse_zero :
    Can (SPARSE ι M, getE (0 : ι →₀ M)) := by
  eff_intro' ι M
  eff_use []
  · eff
  · simp [sparseSum]

@[effect] theorem sparse_single :
    Can (SPARSE ι M, INPUT (i : ι) (x : M), getE (Finsupp.single i x)) := by
  eff_intro' ι M i x
  eff_use [(i,x)]
  · eff
  · simp [sparseSum]

@[effect] theorem sparse_add :
    Can (SPARSE ι M, getE (fun x y : ι →₀ M => x + y)) := by
  eff_intro' ι M (x,h) (y,h')
  eff_obtain l p := h
  eff_obtain m q := h'
  eff_use l ++ m
  · eff
  · rw [← p, ← q]; simp [sparseSum]

/-- Compute an additive map out of Finsupp by computing it on singles. -/
theorem sparse_lift :
    Can (SPARSE ι M, ALL (N : Type*) [AddMonoid N] [ERep N]
        (f : (ι →₀ M) →+ N),
      addOps N ⟶ₑ (INPUT i x, getE (f (Finsupp.single i x))) ⟶ₑ getE f) := by
  eff_intro' ι M N f (x,h)
  eff_obtain l p := h
  rw [← p]
  simp only [sparseSum, map_list_sum, List.map_map, comp_def]
  eff

@[effect] theorem sparse_apply :
    Can (SPARSE ι M, addOps M ⟶ₑ decEqE ι ⟶ₑ
      INPUT i : ι, getE (Finsupp.applyAddHom (M := M) i)) := by
  classical
  eff_intro' ι M i
  eff_apply sparse_lift
  · eff
  · eff_intro j x
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
    eff

@[effect] theorem sparse_coe :
    Can (SPARSE ι M, addOps M ⟶ₑ decEqE ι ⟶ₑ INPUT x : ι →₀ M, getE ⇑x) := by
  eff_intro' ι M x i
  eff_change getE (Finsupp.applyAddHom i x)
  eff

@[effect] theorem sparse_mapDomain :
    Can (SPARSE ι M, ALL (κ : Type*) [ERep κ],
      INPUT f : ι → κ, getE (Finsupp.mapDomain (M := M) f)) := by
  eff_intro' ι M κ f
  eff_change getE (Finsupp.mapDomain.addMonoidHom (M := M) f)
  eff_apply sparse_lift
  · eff
  · simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    eff

@[effect] theorem sparse_lc :
    Can (SPARSE ι M, ALL (R : Type*) [Semiring R] [ERep R] [Module R M],
      addOps M ⟶ₑ smulOps R M ⟶ₑ
      INPUT x : ι → M, getE (Finsupp.linearCombination R x)) := by
  eff_intro' ι M R x
  eff_apply sparse_lift ι R M (Finsupp.linearCombination R x).toAddMonoidHom
  · eff
  · simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single]
    eff

/-- Unbundled form of `sparse_lift`. -/
theorem finsupp_lift :
    Can (SPARSE ι M, ALL (N : Type*) [AddMonoid N] [ERep N]
        (f : (ι →₀ M) → N) (_ : f 0 = 0) (_ : ∀ x y, f (x + y) = f x + f y),
      addOps N ⟶ₑ (INPUT i x, getE (f (Finsupp.single i x))) ⟶ₑ getE f) := by
  eff_intro' ι M N f zero add eff_stop
  eff_apply sparse_lift ι M N ⟨⟨f,zero⟩,add⟩ eff_stop

@[effect] theorem splitOn_finsupp :
    Can (SPARSE ι M, INPUT x : ι →₀ M, ALL A : ETask,
      eCase (INPUT l, ALL _ : x = sparseSum l, A) ⟶ₑ splitOnE x A) := by
  eff_intro' ι M (x,h) A +k
  eff_obtain l p := h
  eff_change A
  eff_apply k l p.symm
  eff

theorem sparse_of_coe :
    Can (SPARSE ι M, ALL x : ι →₀ M, finData ι ⟶ₑ getE ⇑x ⟶ₑ getE x) := by
  classical
  eff_intro' ι M x
  eff_obtain l h := can_listAll_nodup ι
  · eff
  eff_use l.map fun i => (i, x i)
  · eff
  · simp only [sparseSum, List.map_map, comp_def, ← List.sum_toFinset _ h.2]
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h.1]

@[effect] theorem sparse_equivFunOnFinite :
    Can (SPARSE ι M, ALL [Finite ι], addOps M ⟶ₑ finData ι ⟶ₑ
      getE (Finsupp.equivFunOnFinite (α := ι) (M := M))) := by
  eff_intro' ι M
  eff_split
  · eff_intro x
    eff_change getE ⇑x
    eff
  · eff_intro x
    eff_apply sparse_of_coe
    · eff
    · eff_change getE x
      eff

@[effect] theorem sparse_linearEquivFunOnFinite :
    Can (SPARSE ι M, ALL [Finite ι] (R : Type*) [Semiring R] [Module R M],
      addOps M ⟶ₑ finData ι ⟶ₑ getE (Finsupp.linearEquivFunOnFinite R M ι)) := by
  eff_intro' ι M R
  eff_apply sparse_equivFunOnFinite ι M <;> eff

end OAI.NumberTheory.Transcendence.Effective.Vector
