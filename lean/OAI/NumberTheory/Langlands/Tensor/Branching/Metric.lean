module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Flat triangles by CAT inequalities

For the capacity step we will use this flat triangle lemma:
if a Euclidean convex patch sits in a CAT(0) space and homotheties
centered on the patch scale distances to a further point exactly,
the cone joining the patch to the new point is Euclidean.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

structure Between {Z : Type} [MetricSpace Z] (x y z : Z) (t : ℝ) : Prop where
  ht : t ∈ Set.Icc 0 1
  left : dist x z = t * dist x y
  right : dist z y = (1 - t) * dist x y

class CAT (Z : Type) [MetricSpace Z] : Prop where
  exists_between (x y : Z) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : ∃ z, Between x y z t
  sq {x y z : Z} {t : ℝ} (h : Between x y z t) (w : Z) :
    dist z w ^ 2 ≤ (1 - t) * dist x w ^ 2 + t * dist y w ^ 2 -
      (1 - t) * t * dist x y ^ 2

variable {Z : Type} [MetricSpace Z] {x y z u v w : Z} {t : ℝ}

theorem Between.symm (h : Between x y z t) : Between y x z (1 - t) := by
  refine ⟨⟨sub_nonneg.mpr h.ht.2, sub_le_self _ h.ht.1⟩, ?_, ?_⟩
  · rw [dist_comm, h.right, dist_comm x]
  · rw [dist_comm, h.left, dist_comm x, sub_sub_cancel]

variable [CAT Z]

theorem Between.unique (h : Between x y z t) (h' : Between x y w t) : z = w := by
  rw [←dist_eq_zero, ←sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  refine (CAT.sq h w).trans ?_
  rw [h'.left, dist_comm y, h'.right]
  exact le_of_eq (by ring)

/-- CAT Cauchy inequality. -/
theorem CAT.quad (x y u v : Z) :
    dist x u ^ 2 + dist y v ^ 2 ≤
      dist x v ^ 2 + dist y u ^ 2 + 2 * dist x y * dist u v := by
  rcases eq_or_ne x y with rfl | h
  · simp [add_comm]
  rcases eq_or_ne u v with rfl | k
  · simp
  have ha := dist_pos.mpr h
  have hb := dist_pos.mpr k
  let t := dist x y / (dist x y + dist u v)
  have hden : 0 < dist x y + dist u v := by positivity
  have ht : 0 < t := div_pos ha hden
  have ht' : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hp := sub_pos.mpr ht'
  have e : (1-t)*dist x y = t*dist u v := by
    dsimp [t]; field_simp; ring
  obtain ⟨z,hz⟩ := CAT.exists_between x u ⟨ht.le,ht'.le⟩
  obtain ⟨w,hw⟩ := CAT.exists_between y v ⟨ht.le,ht'.le⟩
  have j := CAT.sq hz w
  have j₁ := CAT.sq hw x
  have j₂ := CAT.sq hw u
  rw [dist_comm w, dist_comm y, dist_comm v] at j₁
  rw [dist_comm w, dist_comm v] at j₂
  apply le_of_mul_le_mul_left _ (mul_pos hp ht)
  have e2 := congrArg (fun a => (a - t*dist u v)^2) e
  linear_combination j + (1-t) * j₁ + t * j₂ + sq_nonneg (dist z w) + e2

/-- Equality of scaled distance implies Euclidean comparison equality. -/
theorem Between.sq_exact (h : Between x y u t) (k : Between x z v t)
    (e : dist u v = t * dist y z) :
    dist u z ^ 2 = (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
      (1 - t) * t * dist x y ^ 2 := by
  rcases h.ht.1.eq_or_lt with rfl | ht
  · have : x = u := dist_eq_zero.mp (by rw [h.left,zero_mul])
    simp [this]
  apply le_antisymm (CAT.sq h _)
  have j := CAT.sq k u
  rw [dist_comm v, e, h.left, dist_comm z] at j
  apply le_of_mul_le_mul_left _ ht
  linear_combination j

section Linear
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (x y : E) (t : ℝ) := (1 - t) • x + t • y

theorem mix_sq (x y z : E) (t : ℝ) :
    dist (mix x y t) z ^ 2 = (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
      (1 - t) * t * dist x y ^ 2 := by
  simp only [mix, dist_eq_norm, ←real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem mix_between (x y : E) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Between x y (mix x y t) t := by
  have l : x - mix x y t = t • (x - y) := by
    simp [mix,smul_sub,sub_smul]; abel
  have r : mix x y t - y = (1-t) • (x-y) := by
    simp [mix,smul_sub,sub_smul]; abel
  refine ⟨ht,?_,?_⟩
  · rw [dist_eq_norm,l,norm_smul,Real.norm_of_nonneg ht.1,dist_eq_norm]
  · rw [dist_eq_norm,r,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),dist_eq_norm]


private theorem crossing (x y z : E) {t s : ℝ} (ht : t ∈ Set.Ioc 0 1)
    (hs : s ∈ Set.Ioc 0 1) :
    ∃ a ∈ Set.Ioc (0:ℝ) 1, ∃ b ∈ Set.Ioc (0:ℝ) 1,
    mix x (mix z y s) a = mix z (mix x y t) b := by
  -- coefficients: a s=b t, a+b−a s=1
  let d := t+s-t*s
  obtain ⟨t0,t1⟩ := ht
  obtain ⟨s0,s1⟩ := hs
  have td : t ≤ d := by dsimp [d]; nlinarith
  have sd : s ≤ d := by dsimp [d]; nlinarith
  have d0 := t0.trans_le td
  refine ⟨t/d,⟨div_pos t0 d0,(div_le_one d0).mpr td⟩,s/d,
    ⟨div_pos s0 d0,(div_le_one d0).mpr sd⟩,?_⟩
  have xeq : 1 - t/d = s/d*(1-t) := by field_simp; dsimp [d]; ring
  have zeq : 1 - s/d = t/d*(1-s) := by field_simp; dsimp [d]; ring
  have yeq : t/d*s = s/d*t := by ring
  simp only [mix,smul_add,smul_smul,xeq,zeq,yeq]
  abel

theorem Between.dist_eq (x' y' z' : E) {s : ℝ}
    (h : Between x y u t) (k : Between z y v s)
    (hxy : dist x y = dist x' y') (hzy : dist z y = dist z' y')
    (hxz : dist x z = dist x' z')
    (hxv : dist x v = dist x' (mix z' y' s))
    (hzu : dist z u = dist z' (mix x' y' t)) :
    dist u v = dist (mix x' y' t) (mix z' y' s) := by
  rcases h.ht.1.eq_or_lt with rfl | t0
  · have xu : x = u := dist_eq_zero.mp (by rw [h.left,zero_mul])
    simpa [xu,mix] using hxv
  rcases k.ht.1.eq_or_lt with rfl | s0
  · have zv : z = v := dist_eq_zero.mp (by rw [k.left,zero_mul])
    rw [dist_comm,dist_comm (mix x' y' t)]
    simpa [zv,mix] using hzu
  let u' := mix x' y' t
  let v' := mix z' y' s
  have hu := mix_between x' y' h.ht
  have hv := mix_between z' y' k.ht
  have xu : dist x u = dist x' u' := by rw [h.left,hu.left,hxy]
  have vz : dist v z = dist v' z' := by rw [dist_comm,dist_comm v',k.left,hv.left,hzy]
  have yv : dist y v = dist y' v' := by rw [dist_comm,dist_comm y',k.right,hv.right,hzy]
  apply le_antisymm
  · apply le_of_sq_le_sq _ dist_nonneg
    refine (CAT.sq h v).trans_eq ?_
    rw [hxv,yv,hxy,mix_sq x']
  obtain ⟨a,ha,b,hb,e⟩ := crossing x' y' z' ⟨t0,h.ht.2⟩
    ⟨s0,k.ht.2⟩
  obtain ⟨w,hw⟩ := CAT.exists_between x v (Set.Ioc_subset_Icc_self ha)
  let w' := mix x' v' a
  have hw' : Between z' u' w' b := by
    simpa only [←e] using mix_between z' (mix x' y' t) (Set.Ioc_subset_Icc_self hb)
  have wz : dist z w ≤ dist z' w' := by
    rw [dist_comm,dist_comm z']
    apply le_of_sq_le_sq _ dist_nonneg
    refine (CAT.sq hw z).trans_eq ?_
    rw [hxz,vz,hxv,mix_sq x']
  have wu : dist w' u' ≤ dist w u := by
    have := dist_triangle z w u
    rw [hzu] at this
    change dist z' u' ≤ _ at this
    rw [hw'.left] at wz
    rw [hw'.right]
    linarith
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_comm,dist_comm u]
  have := (sq_le_sq' (by linarith [dist_nonneg (x:=w') (y:=u')]) wu).trans (CAT.sq hw u)
  rw [mix_sq x', xu, hxv] at this
  apply le_of_mul_le_mul_left _ ha.1
  change a * dist v' u' ^ 2 ≤ _
  linear_combination this

end Linear
end OAI.NumberTheory.Langlands.Tensor.Branching
