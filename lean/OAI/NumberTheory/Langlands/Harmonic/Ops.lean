module

public import OAI.NumberTheory.Langlands.KernelScalar
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Coefficients
public import OAI.NumberTheory.Langlands.Harmonic.ModelE

/-!
# Operations with coefficients

Paper 3 §26. Integration is taken with factor `n` (degree of field).
Maps here are given upstairs, whose restriction to invariants is used
for the field curve.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions.Kernel PTensor
open ContinuousLinearMap (compL)

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (n : ℂ)

/-- Exterior product, dual coefficients first. -/
def crossE :
    H.RE (StrongDual ℂ E) 1 →L[ℂ] H.RE E 1 →L[ℂ] H.RE (EndC E) 2 :=
  (H.prodRE 2 (outer E)).bilinearComp
    (H.pullRE (pr 0) (.id _ _)) (H.pullRE (pr 1) (.id _ _))

/-- Integration of scalar classes with trivial twist. -/
def topScalar : H.RE ℂ 1 →L[ℂ] ℂ :=
  n • (H.q.top.comp (leftSlice (.id ℂ ℂ)))

/-- Cup product with evaluation of coefficients, integrated. -/
def pairE :
    H.RE E 1 →L[ℂ] H.RE (StrongDual ℂ E) 1 →L[ℂ] ℂ :=
  (compL ℂ _ _ _ (H.topScalar n)).comp (H.prodRE 1 (evaluate E))

/-- Trace on diagonal, integrated. -/
def diagE [FiniteDimensional ℂ E] : H.RE (EndC E) 2 →L[ℂ] ℂ :=
  (H.topScalar n).comp (H.pullRE dd (tr E))

/-- Integration along first factor, from square to unary. -/
def firstE : H.RE E 2 →L[ℂ] H.RE E 1 :=
  n • PTensor.map (.id _ _) H.overFirst


/-- Integration along middle factor, from cube to square. -/
def middleFactor : H.RE E 3 →L[ℂ] H.RE E 2 :=
  n • PTensor.map (.id _ _) H.overMiddle

/-- Action of a kernel. -/
def actE :
    H.RE (EndC E) 2 →L[ℂ] H.RE E 1 →L[ℂ] H.RE E 1 :=
  ((compL ℂ _ _ _ (H.firstE E n)).comp
    ((H.prodRE 2 (feed E)).comp (H.pullRE (pr 0) (.id _ _)))).flip

/-- Convolution via the cube. -/
def cubeE :
    H.RE (EndC E) 2 →L[ℂ] H.RE (EndC E) 2 →L[ℂ] H.RE (EndC E) 2 :=
  (compL ℂ _ _ _ (H.middleFactor (EndC E) n)).comp
    ((H.prodRE 3 (thenDo E)).bilinearComp
      (H.pullRE p12 (.id _ _)) (H.pullRE p23 (.id _ _)))

lemma crossE_tmul (l y a x) :
    H.crossE E (l ⊗πₜ[ℂ] y) (a ⊗πₜ[ℂ] x) =
      outer E l a ⊗πₜ[ℂ] H.scalarChart.cross y x := by
  simp [crossE, pullRE, prodRE, scalar_cross]

lemma topScalar_tmul (c x) :
    H.topScalar n (c ⊗πₜ[ℂ] x) = n * (c * H.q.top x) := by
  simp [topScalar]

lemma pairE_tmul (a x l y) :
    H.pairE E n (a ⊗πₜ[ℂ] x) (l ⊗πₜ[ℂ] y) =
      n * (l a * H.q.top (x*y)) := by
  simp only [pairE, prodRE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, Arena.prodTwist_tmul]
  exact H.topScalar_tmul _ _ _


lemma diagE_tmul [FiniteDimensional ℂ E] (A w) :
    H.diagE E n (A ⊗πₜ[ℂ] w) = n * (tr E A * H.q.top (H.pullR dd w)) := by
  rw [diagE, ContinuousLinearMap.comp_apply, pullRE, map_tmul]
  exact H.topScalar_tmul _ _ _

lemma actE_tmul (A w a x) :
    H.actE E n (A ⊗πₜ[ℂ] w) (a ⊗πₜ[ℂ] x) =
      n • (A a ⊗πₜ[ℂ] H.squareAct w x) := by
  have ha : H.squareAct w x = _ := H.scalar_act w x
  simp [actE, firstE, prodRE, pullRE, ha, feed]

lemma cubeE_tmul (A w B v) :
    H.cubeE E n (A ⊗πₜ[ℂ] w) (B ⊗πₜ[ℂ] v) =
      n • (thenDo E A B ⊗πₜ[ℂ] H.scalarChart.cube w v) := by
  simp [cubeE, middleFactor, prodRE, pullRE]

lemma crossE_homog {i j y x}
    (hy : (H.grE (StrongDual ℂ E) 1).Homog i y)
    (hx : (H.grE E 1).Homog j x) :
    (H.grE (EndC E) 2).Homog (i+j) (H.crossE E y x) :=
  H.prodRE_homog _ (H.pullRE_pres _ _ hy) (H.pullRE_pres _ _ hx)

lemma pairE_unmatched {d e : Fin 3} (hne : d.rev ≠ e) {x y}
    (hx : (H.grE E 1).Homog d.val x)
    (hy : (H.grE (StrongDual ℂ E) 1).Homog e.val y) :
    H.pairE E n x y = 0 := by
  refine hx.twist_induction (P := fun x => H.pairE E n x y = 0) ?_ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a x hx
    refine hy.twist_induction (P := fun y => H.pairE E n _ y = 0) ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro l y hy
      rw [pairE_tmul, H.top_unmatched hne hx hy, mul_zero, mul_zero]
    · intro y z hy hz; simp [hy, hz]
  · intro x z hx hz; simp [hx, hz]

variable [FiniteDimensional ℂ E]

lemma diagE_cross (d : Fin 3) {y x}
    (hy : (H.grE (StrongDual ℂ E) 1).Homog d.rev.val y)
    (hx : (H.grE E 1).Homog d.val x) :
    H.diagE E n (H.crossE E y x) = (-1) ^ d.val * H.pairE E n x y := by
  let p y x := H.diagE E n (H.crossE E y x) = (-1) ^ d.val * H.pairE E n x y
  refine hy.twist_induction (P := fun y => p y x) ?_ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro l y hy
    refine hx.twist_induction (P := p _) ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a x hx
      have h : H.pullR dd (H.scalarChart.cross y x) = y * x := H.dd_box y x
      unfold p
      rw [crossE_tmul, diagE_tmul, tr_outer, h, H.top_diag_sign d hy hx, pairE_tmul]
      rw [show evaluate E a l = l a from rfl]
      ring
    · unfold p; intro x z hx hz; simp [hx, hz, mul_add]
  · unfold p; intro y z hy hz; simp [hy, hz, mul_add]

lemma actE_cross (y x a) :
    H.actE E n (H.crossE E y x) a = H.pairE E n a y • x := by
  induction y using PTensor.leftInduction with
  | add _ _ h k => simp [h,k,add_smul]
  | tmul l y =>
    induction x using PTensor.leftInduction with
    | add _ _ h k => simp [h,k]
    | tmul b x =>
      induction a using PTensor.leftInduction with
      | add _ _ h k => simp [h,k, add_smul]
      | tmul c a =>
        rw [crossE_tmul, actE_tmul, pairE_tmul]

        have h : H.squareAct (H.scalarChart.cross y x) a = H.q.top (a*y) • x :=
          H.squareAct_box y x a
        rw [h]
        simp [outer, smul_smul, mul_comm]

omit [FiniteDimensional ℂ E] in
private lemma thenDo_outer (l v k u) :
    thenDo E (outer E l v) (outer E k u) = k v • outer E l u := by
  ext
  simp [thenDo, outer, smul_smul, mul_comm]

lemma cubeE_cross (y x y' x') :
    H.cubeE E n (H.crossE E y x) (H.crossE E y' x') =
      H.pairE E n x y' • H.crossE E y x' := by
  induction y using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul l y =>
    induction x using PTensor.leftInduction with
    | add _ _ h k => simp [h,k,add_smul]
    | tmul v x =>
      induction y' using PTensor.leftInduction with
      | add _ _ h k => simp [h,k,add_smul]
      | tmul k y' =>
        induction x' using PTensor.leftInduction with
        | add _ _ h k => simp [h,k]
        | tmul u x' =>
          have h : H.scalarChart.cube (H.scalarChart.cross y x) (H.scalarChart.cross y' x') =
              H.q.top (x*y') • H.scalarChart.cross y x' :=
            H.scalar_cube_box y x y' x'
          rw [crossE_tmul, crossE_tmul, cubeE_tmul, thenDo_outer, h, pairE_tmul, crossE_tmul]
          simp [smul_smul, mul_comm]


variable [CompleteSpace E]

def boxE :
    H.RE (StrongDual ℂ E) 1 ⊗π[ℂ] H.RE E 1 ≃L[ℂ] H.RE (EndC E) 2 :=
  (shuffle _ _ _ _).trans (PTensor.congr (outerEquiv E) H.scalarChart.box)

lemma boxE_tmul (y x) :
    H.boxE E (y ⊗πₜ[ℂ] x) = H.crossE E y x := by
  induction y using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul l y =>
    induction x using PTensor.leftInduction with
    | add _ _ h k => simp [h,k]
    | tmul v x =>
      rw [crossE_tmul, boxE, ContinuousLinearEquiv.trans_apply, shuffle_tmul, congr_tmul,
        outerEquiv_tmul]
      rfl

end OAI.NumberTheory.Langlands.Harmonic
