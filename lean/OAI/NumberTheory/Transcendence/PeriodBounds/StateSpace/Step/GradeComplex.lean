module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientTensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address

/-!
# Grading and reindexing; complex grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

section Rel

variable [TensorFacts] [GradeLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

variable {μ ν : Type} [Finite μ] [Finite ν] [Arena.Facts]

def gradeRel (n : ℕ) (e : ι ≃ μ) : box ι n ⇝ box μ n := ((radial n).relabel e).toEquiv

omit [TensorFacts] [GradeLaw] [A.FlagInterpolation] [A.Fold] [Finite ι] [Finite κ] [Finite μ] [Finite ν] in
lemma pair_gradeRel (n : ℕ) (e : ι ≃ μ) (f : κ ≃ ν) (x : A (box (ι ⊕ κ) n)) :
    (radial n).q (run (gradeRel n (e.sumCongr f)) x) = run (gradeRel n e) ((radial n).q x) ∧
    (radial n).k (run (gradeRel n (e.sumCongr f)) x) = run (gradeRel n f) ((radial n).k x) := by
  let d : box (ι ⊕ κ) n ≃ box ι n × box κ n := (radial n).divide.toEquiv
  let d' : box (μ ⊕ ν) n ≃ box μ n × box ν n := (radial n).divide.toEquiv
  have h (a b) : d' (gradeRel n (e.sumCongr f) (d.symm (a,b))) = (gradeRel n e a, gradeRel n f b) := by
    apply d'.eq_symm_apply.mp
    apply (gradeRel n (e.sumCongr f)).eq_symm_apply.mp
    funext i
    cases i with
    | inl i => exact congrFun ((gradeRel n e).symm_apply_apply a).symm i
    | inr i => exact congrFun ((gradeRel n f).symm_apply_apply b).symm i
  exact ⟨Arena.gradeQ_run _ _ _ _ _ h x, Arena.gradeK_run _ _ _ _ _ h x⟩

open AmbientSpace.Tensor

lemma gradeQ_reindex (e : ι ≃ μ) (f : κ ≃ ν) (x : StateSpace A t (ι ⊕ κ)) :
    (x.reindex (e.sumCongr f)).gradeQ = x.gradeQ.reindex e := by
  apply ext
  rw [val_gradeQ, val_reindex, val_reindex, val_gradeQ]
  have h := AmbientSpace.holds_rep x.val
  exact (holds_reindex _ h).gradeQ.unique ((holds_reindex _ h.gradeQ).congr
    (.of_forall fun n => (pair_gradeRel n e f (x.val.rep n)).1.symm))

lemma gradeK_reindex (e : ι ≃ μ) (f : κ ≃ ν) (x : StateSpace A t (ι ⊕ κ)) :
    (x.reindex (e.sumCongr f)).gradeK = x.gradeK.reindex f := by
  apply ext
  rw [val_gradeK, val_reindex, val_reindex, val_gradeK]
  have h := AmbientSpace.holds_rep x.val
  exact (holds_reindex _ h).gradeK.unique ((holds_reindex _ h.gradeK).congr
    (.of_forall fun n => (pair_gradeRel n e f (x.val.rep n)).2.symm))

end Rel

namespace ComplexGrading

variable [TensorFacts] [GradeLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

lemma sq_cgrade (x y : ComplexState A t (ι ⊕ κ)) :
    dist x.cgradeQ y.cgradeQ ^ 2 + dist x.cgradeK y.cgradeK ^ 2 ≤ dist x y ^ 2 := by
  unfold cgradeQ cgradeK
  exact (sq_grade ..).trans (by rw [(isometry_reindex _).dist_eq])

lemma length_cgrade {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeQ.length + x.cgradeK.length = x.length := by
  unfold cgradeQ cgradeK
  exact (length_grade (h.reindex _)).trans (length_reindex ..)

lemma close_cgradeQ {a : Bond} {S : ℝ} {x : ComplexState A t (ι ⊕ κ)} (h : x.Close a S) :
    x.cgradeQ.Close a S := by
  exact close_gradeQ (h.reindex _)

lemma localized_cgradeQ {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeQ.Localized := by
  exact localized_gradeQ (h.reindex _)

lemma cgradeQ_ctensor (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).cgradeQ = x := by
  rw [ctensor, cgradeQ, reindex_symm', gradeQ_tensor]

lemma close_cgradeK {a : Bond} {S : ℝ} {x : ComplexState A t (ι ⊕ κ)} (h : x.Close a S) :
    x.cgradeK.Close a S := by
  exact close_gradeK (h.reindex _)

lemma localized_cgradeK {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeK.Localized := by
  exact localized_gradeK (h.reindex _)

lemma cgradeK_ctensor (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).cgradeK = y := by
  rw [ctensor, cgradeK, reindex_symm', gradeK_tensor]

lemma csplit_swap {x : ComplexState A t (ι ⊕ κ)}
      (h : (x.cpower Bool).creindex (swapRight ι κ) = x.cpower Bool) :
    x = x.cgradeQ.ctensor x.cgradeK := by
  unfold cgradeQ cgradeK ctensor
  rw [eq_comm, reindex_eq_iff, Equiv.symm_symm, eq_comm]
  apply split_swap
  apply address_injective
  let d := Equiv.sumProdDistrib ι κ Bool
  let p : ((Bool × (ι ⊕ κ)) × Bool) → Bool × ((ι × Bool) ⊕ (κ × Bool)) :=
    fun z => (z.1.1,d (z.1.2,z.2))
  have g := congrArg (address p) h
  simp only [address_creindex, address_cpower] at g
  simp only [address_reindex, address_power]
  refine Eq.trans ?_ g
  refine Finset.prod_congr rfl fun b _ => ?_
  refine congrArg (address · x) (funext ?_)
  rintro ⟨_ | _,_⟩ <;> rfl

def route (ν ι : Type) : ν × (ι × Bool) ≃ (ν × ι) × Bool :=
  (Equiv.prodAssoc ..).symm

omit [GradeLaw] in
lemma shuffle {ν : Type} [Finite ν] (x : ν → ComplexState A t (ι ⊕ κ)) :
    ((cpile x).creindex (Equiv.prodSumDistrib ..)).reindex (Equiv.sumProdDistrib ..) =
      ((pile fun j => (x j).reindex (Equiv.sumProdDistrib ..)).reindex
        (Equiv.prodSumDistrib ..)).reindex ((route ν ι).sumCongr (route ν κ)) := by
  let := Fintype.ofFinite ν
  apply address_injective
  simp only [address_reindex, address_creindex, address_cpile, address_pile]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine congrArg (address · (x i)) (funext ?_)
  rintro ⟨_ | _,_⟩ <;> rfl

variable [Arena.Facts]

lemma cgradeQ_cpile {ν : Type} [Finite ν] (x : ν → ComplexState A t (ι ⊕ κ)) :
    ((cpile x).creindex (Equiv.prodSumDistrib ..)).cgradeQ = cpile fun i => (x i).cgradeQ := by
  rw [cgradeQ, shuffle, gradeQ_reindex, gradeQ_pile]
  rfl

lemma cgradeK_cpile {ν : Type} [Finite ν] (x : ν → ComplexState A t (ι ⊕ κ)) :
    ((cpile x).creindex (Equiv.prodSumDistrib ..)).cgradeK = cpile fun i => (x i).cgradeK := by
  rw [cgradeK, shuffle, gradeK_reindex, gradeK_pile]
  rfl

end ComplexGrading

theorem CGradeLaw.of_prerequisites [Arena.Facts] [TensorFacts] [GradeLaw] : CGradeLaw where
  sq_cgrade := ComplexGrading.sq_cgrade
  length_cgrade := ComplexGrading.length_cgrade
  csplit_swap := ComplexGrading.csplit_swap
  close_cgradeQ := ComplexGrading.close_cgradeQ
  localized_cgradeQ := ComplexGrading.localized_cgradeQ
  cgradeQ_ctensor := ComplexGrading.cgradeQ_ctensor
  close_cgradeK := ComplexGrading.close_cgradeK
  localized_cgradeK := ComplexGrading.localized_cgradeK
  cgradeK_ctensor := ComplexGrading.cgradeK_ctensor
  cgradeQ_cpile := ComplexGrading.cgradeQ_cpile
  cgradeK_cpile := ComplexGrading.cgradeK_cpile

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
