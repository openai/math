module

public import OAI.NumberTheory.ShaAV.Smooth.Velocity
public import OAI.NumberTheory.ShaAV.Smooth.Affine
public import OAI.NumberTheory.ShaAV.Inf.Eval

/-!
# Chart-independent tangent tests

In each chart at a point the lifts over multi-dual numbers are just families of
tangent vectors. Linear independence can be tested intrinsically by the action
of linear combinations on the algebra of definition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV.Inf

variable {X : PV} {σ : Type*} (p : X.Inf (MultiDual σ)) {i : X.ι}
open MvPolynomial

/-- Directions in affine coordinates. -/
def dirsAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  (p.aff i k).snd j

lemma dirsAff_lead : p.dirsAff (X.lead p.base) = p.dirs := by
  funext j k
  simp [dirsAff, dirs]

lemma dual_fst_aff (i k : X.ι) :
    (p.aff i k).fst = X.aff p.base i k :=
  p.res_aff i k

lemma ext_dirsAff {q : X.Inf (MultiDual σ)} (hi : X.coord p.base i ≠ 0)
    (hb : p.base = q.base) (he : p.dirsAff i = q.dirsAff i) : p = q := by
  apply p.ext_aff hb hi
  funext k
  exact TrivSqZeroExt.ext (by simp [dual_fst_aff, hb]) (funext fun j => congrFun (congrFun he j) k)

lemma dirsAff_mem_tangent (hi : X.coord p.base i ≠ 0) (j : σ) :
    p.dirsAff i j ∈ X.tangent p.base i := by
  rw [X.mem_tangent_aff hi]
  refine ⟨by simp [dirsAff, p.aff_self hi], fun d f hf hv => ?_⟩
  have h := MultiDual.snd_aeval f (p.aff i) j
  rw [p.aeval_aff hf, p.vanish hf hv, mul_zero] at h
  simp_rw [dual_fst_aff] at h
  exact h.symm

lemma exists_dirsAff {x : X} (hi : X.coord x i ≠ 0)
    {v : σ → X.ι → ℂ} (hv : ∀ j, v j ∈ X.tangent x i) :
    ∃ p : X.Inf (MultiDual σ), p.base = x ∧ p.dirsAff i = v := by
  simp_rw [X.mem_tangent_aff hi] at hv
  let z : X.ι → MultiDual σ := fun k => (X.aff x i k, fun j => v j k)
  have hzi : z i = 1 := by
    exact TrivSqZeroExt.ext (by simp [z, PV.aff, hi]) (funext fun j => (hv j).1)
  have hz {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval z f = 0 := by
    apply TrivSqZeroExt.ext
    · rw [MultiDual.fst_aeval]
      exact X.eval_aff_eq_zero hf h x i
    · funext j
      rw [MultiDual.snd_aeval]
      exact (hv j).2 d f hf h
  obtain ⟨q, hq, he⟩ := X.exists_inf_aff x hi z hzi (fun _ => rfl) hz
  refine ⟨q, hq, ?_⟩
  funext j k
  rw [dirsAff, he]
  rfl

variable [Fintype σ]

/-- Test a linear combination by mapping down to one direction. -/
def testDir (c : σ → ℂ) : MultiDual σ →ₐ[ℂ] MultiDual Unit :=
  TrivSqZeroExt.map
    { toFun := fun f _ => ∑ j, c j * f j
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }

lemma dirsAff_map_testDir (c : σ → ℂ) (i : X.ι) (u : Unit) :
    (p.map (testDir c)).dirsAff i u = ∑ j, c j • p.dirsAff i j := by
  funext k
  rw [dirsAff, map_aff, testDir, TrivSqZeroExt.snd_map, Finset.sum_apply]
  rfl

lemma linearIndependent_dirsAff_iff (hi : X.coord p.base i ≠ 0) :
    LinearIndependent ℂ (p.dirsAff i) ↔
      ∀ c, p.map (testDir c) = p.map (testDir 0) → ∀ j, c j = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun c => imp_congr ?_ Iff.rfl
  constructor
  · intro he
    refine ext_dirsAff _ (i := i) ?_ ?_ ?_
    · exact hi
    · rfl
    funext u
    simp [dirsAff_map_testDir, he]
  · intro he
    rw [← dirsAff_map_testDir _ c i (), he]
    simp [dirsAff_map_testDir]

lemma linearIndependent_dirs_iff (hi : X.coord p.base i ≠ 0) :
    LinearIndependent ℂ p.dirs ↔ LinearIndependent ℂ (p.dirsAff i) := by
  rw [← dirsAff_lead, p.linearIndependent_dirsAff_iff (by simp), p.linearIndependent_dirsAff_iff hi]

end SAV.PV.Inf
