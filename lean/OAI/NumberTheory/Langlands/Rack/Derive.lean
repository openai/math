module

public import OAI.NumberTheory.Langlands.Rack.Weak.Project
import OAI.NumberTheory.Langlands.LMS.GradingRules
import OAI.NumberTheory.Langlands.LMS.Slope
import OAI.NumberTheory.Langlands.Tits

/-!
# Propagation within a generated local system

Complete the criterion: projected tests on a family closed under
basic operations and containing enough constants imply joint tests.

The derived class, closed under harmonic grades, is also closed under
basic operations: one can push through any grades in the inputs,
retaining harmonicity. Thus it has all constants. Joins are graded
outputs, so their rank passes the Jensen test, sufficient.
-/

public section

namespace OAI.NumberTheory.Langlands.Rack.Weak

open _root_.Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {Ω : Type*} {J : JensenTest Ω}
  {g : Gens S Ω} (G : Start J g)
  {A B : Row C} {x : Ω → S A} {y : Ω → S B}

namespace Derive

lemma congr (hx : Derive J g x) {z} (e : ∀ s, x s = z s) : Derive J g z :=
  (funext e : x = z) ▸ hx

private lemma from_proj (h : A.Same B) {z} (hz : Derive J g z)
    (eqn : deflect J x = 0) (e : ∀ s, x s = S.proj h (z s)) : Derive J g x := by
  rw [funext e] at eqn ⊢
  exact proj h hz eqn

private lemma from_rest (h : A.Same B) {z} (hz : Derive J g z)
    (eqn : deflect J y = 0) (e : ∀ s, y s = S.rest h (z s)) : Derive J g y := by
  rw [funext e] at eqn ⊢
  exact rest h hz eqn

private lemma block_comm (h : A.Same B)
    (hx : Derive J g (fun s => S.sum h (x s) (y s))) :
    Derive J g (fun s => S.sum h.symm (y s) (x s)) :=
  (hx.act (.sumComm h)).congr fun _ => S.act_sumComm ..

private lemma block_deflect (hx : deflect J x = 0) (hy : deflect J y = 0)
    (h : A.Same B) : deflect J (fun s => S.sum h (x s) (y s)) = 0 := by
  apply (mul_eq_zero.mp _).resolve_left h.sum.dim_pos.ne'
  rw [deflect_linear J (fun s => S.rk_sum h (x s) (y s)), hx,hy]
  simp

private lemma block_left (hx : Derive J g x) (hy : deflect J y = 0)
    (base : ∀ {E z}, z ∈ g E → ∀ h : E.Same B, Derive J g (fun s => S.sum h (z s) (y s)))
    (h : A.Same B) : Derive J g (fun s => S.sum h (x s) (y s)) := by
  induction hx with
  | basic hx => exact base hx h
  | act _ e ih =>
    let k := e.same.trans h
    exact ((ih k).act (e.sum (.refl B) k)).congr (fun s => by rw [LMS.act_sum,LMS.act_refl])
  | proj k _ eqn ih =>
    apply block_comm h.symm
    have hz := block_comm _ (ih (h.symm.sumRight k).symm)
    exact from_proj _ (hz.act (Row.Iso.sumAssoc h.symm k).symm)
      (block_deflect hy eqn _) (fun _ => (S.proj_prepend ..).symm)
  | rest k _ eqn ih =>
    exact from_rest _ ((ih (k.sumLeft h)).act (.sumAssoc k h))
      (block_deflect eqn hy _) (fun _ => (S.rest_append ..).symm)
  | limit _ lim ih =>
    refine limit (fun n => ih n h) (Metric.tendstoUniformly_iff.mpr ?_)
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp lim ε hε] with n hn s
    exact (S.dist_sum_le ..).trans_lt (max_lt (hn s) (by simpa))

include G in
lemma sum (hx : Derive J g x) (hy : Derive J g y) (h : A.Same B) :
    Derive J g (fun s => S.sum h (x s) (y s)) := by
  refine block_left hx (hy.defect G) ?_ h
  intro E z hz k
  exact block_comm _ (block_left hy (G.defect hz)
    (fun hw l => basic (G.sum hw hz l)) k.symm)

private lemma product_comm (hx : Derive J g (fun s => S.mul (x s) (y s))) :
    Derive J g (fun s => S.mul (y s) (x s)) :=
  (hx.act (.mulComm ..)).congr fun _ => S.act_mulComm ..

private lemma product_deflect (hx : deflect J x = 0) (hy : deflect J y = 0) :
    deflect J (fun s => S.mul (x s) (y s)) = 0 := by
  simp only [deflect, LMS.rk_mul, Mean.add, add_sub_add_comm]
  exact (show deflect J x + deflect J y = 0 by rw [hx,hy,add_zero])

private lemma product_left (hx : Derive J g x) (hy : deflect J y = 0)
    (base : ∀ {E z}, z ∈ g E → Derive J g (fun s => S.mul (z s) (y s))) :
    Derive J g (fun s => S.mul (x s) (y s)) := by
  induction hx with
  | basic hx => exact base hx
  | act _ e ih =>
    exact (ih.act (e.mul (.refl B))).congr (fun _ => by rw [LMS.act_mul,LMS.act_refl])
  | proj h _ eqn ih =>
    exact from_proj _ (ih.act (.sumMul h B)) (product_deflect eqn hy)
      (fun _ => (S.proj_act_sumMul ..).symm)
  | rest h _ eqn ih =>
    exact from_rest _ (ih.act (.sumMul h B)) (product_deflect eqn hy)
      (fun _ => (S.rest_act_sumMul ..).symm)
  | limit _ lim ih =>
    refine limit ih (Metric.tendstoUniformly_iff.mpr ?_)
    intro ε hε
    simpa only [LMS.dist_mul_left] using Metric.tendstoUniformly_iff.mp lim ε hε

include G

lemma mul (hx : Derive J g x) (hy : Derive J g y) :
    Derive J g (fun s => S.mul (x s) (y s)) := by
  refine product_left hx (hy.defect G) ?_
  intro E z hz
  exact product_comm (product_left hy (G.defect hz)
    (fun hw => basic (G.mul hw hz)))

lemma shift (hx : Derive J g x) {f} (hf : f ∈ J.h) :
    Derive J g (fun s => shift (x s) (f s)) := by
  have hy := mul G (basic (G.scalar 1 hf)) hx
  exact (hy.act (.oneMul A)).congr fun _ => by
    rw [LMS.shift_mul,LMS.act_shift,LMS.act_oneMul]

lemma const (x : S A) : Derive J g (fun _ => x) := by
  let F : LMS.Subsys S := {
    has := fun x => Derive J g (fun _ => x)
    zero := fun B => (basic (G.scalar B (J.const_mem 0))).congr (fun _ => by simp)
    act := fun hx e => act hx e
    shift := fun hx c => shift G hx (J.const_mem c)
    sum := fun hx hy h => sum G hx hy h
    mul := fun hx hy => mul G hx hy
    proj := fun h _ hx => proj h hx (deflect_const ..)
    rest := fun h _ hx => rest h hx (deflect_const ..)
    sup := by
      intro B y z hy hz
      have h := (sum G hy hz .rfl).act (.shear .rfl (aid _))
      exact from_proj .rfl (h.act (.sumComm .rfl))
        (deflect_const ..) (fun _ => (S.proj_swap_shear_sum ..).symm)
    inf := by
      intro B y z hy hz
      have h := (sum G hy hz .rfl).act (.shear .rfl (aid _))
      exact from_rest .rfl (h.act (.sumComm .rfl))
        (deflect_const ..) (fun _ => (S.rest_swap_shear_sum ..).symm)
    closed := by
      intro B
      refine isSeqClosed_iff_isClosed.mp ?_
      intro y z hy lim
      refine limit hy (Metric.tendstoUniformly_iff.mpr ?_)
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with n hn s
      exact (dist_comm _ _).trans_lt hn
  }
  exact G.generates F (fun _ _ hx => basic hx) x

lemma of_word (hx : In J S g x) : Derive J g x := by
  induction hx with
  | var hx => exact basic hx
  | const z => exact const G z
  | act e _ ih => exact act ih e
  | sum h _ _ ix iy => exact sum G ix iy h
  | mul _ _ ix iy => exact mul G ix iy
  | shift hh _ ih => exact shift G ih hh

end Derive

include G in
theorem Start.joint : Joint J S g where
  bounded := G.bounded
  rank hx := sub_eq_zero.mp (G.defect hx)
  test {A x} hx z := by
    have w := Derive.sum G (Derive.of_word G hx) (Derive.const G z) .rfl
    have h := (w.act (.shear .rfl (aid _))).probe G .rfl (.sumComm .rfl)
    simp only [LMS.proj_swap_shear_sum, deflect, sub_nonneg] at h
    simpa only [gap_eq, Mean.sub, Mean.const, sub_le_sub_iff_right] using h

-- From squared-distance tests to projection: look along a negative probe ray
-- and recover its Busemann function (a multiple of projected rank).
-- The limit in the mean is harmless because convergence is uniform on bounded sets.

private lemma mean_Q {X : Type*} [MetricSpace X] [CAT0 X]
    (μ : Mean Ω) (ξ : Tits X) (o : X) {f : Ω → X} (hf : HasBound f) :
    Tendsto (fun t => μ (fun s => ξ.Q o (f s) t)) atTop
      (𝓝 (μ (fun s => ξ.busemann o (f s)))) := by
  obtain ⟨R,hR⟩ := hf.dist_le o
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)) (a := R^2)))
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine μ.dist_le (fun s => ?_)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ξ.busemann_le_Q _ _ ht))]
  apply (sub_le_iff_le_add'.mpr (ξ.Q_le _ _ ht)).trans
  rw [dist_comm,id_eq]
  gcongr
  exact hR s

lemma Quadratic.probe (q : Quadratic J x) (hx : HasBound x) : Probe J x := by
  intro B D h e
  have hf : HasBound (fun s => S.act e (x s)) := by
    obtain ⟨R,hR⟩ := hx.dist_le 0
    exact .of_dist_le (fun s => ((S.isometry_act e).dist_eq _ 0).trans_le (hR s))
  rw [deflect, sub_nonneg]
  have pos := div_pos B.dim_pos h.sum.dim_pos
  apply le_of_mul_le_mul_left _ pos
  rw [← Mean.const_mul]
  simp_rw [← S.probe_busemann]
  refine le_of_tendsto_of_tendsto (Tits.tendsto_Q ..) (mean_Q _ _ _ hf) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have he := (S.probe_isGeoRay h).titsEnd_ray ht.le
  rw [S.probe_zero] at he
  simp_rw [Tits.Q, he, Mean.div_const, Mean.sub, Mean.const]
  gcongr
  exact q h e t

end OAI.NumberTheory.Langlands.Rack.Weak

theorem OAI.NumberTheory.Langlands.Rack.quadraticAPI : Rack.QuadraticAPI where
  joint b q := Rack.Weak.Start.joint
    ⟨b, fun hx => Rack.Weak.Quadratic.probe (q hx) (b.bounded hx)⟩
