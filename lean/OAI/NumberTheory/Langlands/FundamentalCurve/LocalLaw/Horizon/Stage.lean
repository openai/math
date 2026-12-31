module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Struts

/-!
# Coordinate operations on the stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}

@[simp] lemma radius_zero (i : Vertex) : radius i (0 : Stage G) = refR i := by
  simp [radius]

variable (G) in
def height (i : Vertex) : Stage G →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.proj i)

variable (G) in
def theta (i : Vertex) : Stage G →L[ℝ] LieAlg G :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.proj i)

@[simp] lemma height_apply (i : Vertex) (x : Stage G) :
    height G i x = (x i).1 := rfl

@[simp] lemma theta_apply (i : Vertex) (x : Stage G) :
    theta G i x = (x i).2 := rfl

lemma silk_radius (i : Vertex) : Silk (radius i) x :=
  silk_of (contDiff_const.mul (height G i).contDiff.exp)

lemma crank_radius (s : Framed B) (i : Vertex) (x u) :
    crank B (radius i) x u = radius i x * (u i).1 := by
  have k := ((height G i).hasFDerivAt (x:=x)).exp.const_mul (refR i)
  have e := DFunLike.congr_fun k.fderiv (B x u)
  change crank B _ x u = refR i * (Real.exp (x i).1 * (B x u i).1) at e
  rw [s.height,← mul_assoc] at e
  exact e

lemma crank_radius₂ (s : Framed B) (i : Vertex) (u v) :
    crank B (crank B (radius i)) 0 u v = refR i * (u i).1 * (v i).1 := by
  rw [← crank_eval B ((silk_radius i).crank s.silk)]
  simp only [crank_radius s]
  rw [crank_mul B (silk_radius i) silk_const,crank_radius s,radius_zero,crank_const,
    zero_apply,mul_zero,add_zero]

@[simp] lemma axis_none (i : Vertex) : axis G (i,none) = radialAxis G i := rfl
@[simp] lemma axis_some (i : Vertex) (k) : axis G (i,some k) = angleAxis i (axes G k) := rfl

@[simp] lemma radial_axis_here (i : Vertex) : radialAxis G i i = (1,0) := by
  simp [radialAxis]

@[simp] lemma radial_axis_there {i j : Vertex} (n : j ≠ i) : radialAxis G i j = 0 := by
  simp [radialAxis,n]

@[simp] lemma angle_axis_here (i : Vertex) (x : LieAlg G) :
    angleAxis i x i = (0,x) := by simp [angleAxis]

@[simp] lemma angle_axis_there {i j : Vertex} (n : j ≠ i) (x : LieAlg G) :
    angleAxis i x j = 0 := by simp [angleAxis,n]

@[simp] lemma axis_there {i j : Vertex} (n : j ≠ i) (k) : axis G (i,k) j = 0 := by
  cases k <;> simp [n]

variable (G) in
def angleEmbed (i : Vertex) : LieAlg G →L[ℝ] Stage G :=
  (ContinuousLinearMap.single (i:=i) ..).comp (ContinuousLinearMap.inr ..)

lemma angleEmbed_apply (i : Vertex) (x : LieAlg G) :
    angleEmbed G i x = angleAxis i x := rfl

@[simp] lemma motor_none : motor J none = 1 := rfl
@[simp] lemma motor_some (k) : motor J (some k) = J (axes G k) := rfl

lemma cord_velocity (J : Wheel G V) (v : Vertex → V) (u : V) (i : Vertex) :
    velocity (axis G) (cord J v) u i = (⟪u,v i⟫,aim J u (v i)) := by
  unfold velocity
  rw [Finset.sum_apply,Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_option, aim_eq]
    simp [cord,Prod.smul_mk, real_inner_comm]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · intro j _ n
    exact Finset.sum_eq_zero (fun k _ => by simp [Ne.symm n])
  · simp

lemma Strut.zero {i j : Vertex} {d} (S : Strut B J i j d) :
    d 0 = refR j - refR i := by
  rw [S.diag.self_of_nhds rfl,radius_zero,radius_zero]

lemma Strut.other {i j k : Vertex} {d} (S : Strut B J i j d) (s : Framed B)
    (ik : i ≠ k) (jk : j ≠ k) (sx : Silk d x)
    (l : Loc G) :
    crank B d x (axis G (k,l)) = 0 := by
  let v := B x (axis G (k,l))
  let f (t : ℝ) := x + t • v
  have vi : v i = 0 := s.slot_zero _ _ _ (axis_there ik l)
  have vj : v j = 0 := s.slot_zero _ _ _ (axis_there jk l)
  have z : f 0 = x := by simp [f]
  have k : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h := (show HasFDerivAt d (fderiv ℝ d x) (f 0) from z.symm ▸ sx.has).comp_hasDerivAt 0 k
  refine h.unique ?_
  have e : d ∘ f = fun _ => d x :=
    funext fun _ => S.pair _ x (by simp [f,vi]) (by simp [f,vj])
  rw [e]
  exact hasDerivAt_const ..

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
