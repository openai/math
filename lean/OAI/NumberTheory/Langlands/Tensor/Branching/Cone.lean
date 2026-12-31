module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Metric
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join

/-!
# Joining a convex patch with a further point
-/

noncomputable section
open scoped Pointwise RealInnerProductSpace

namespace OAI.NumberTheory.Langlands.Tensor.Branching

variable {E Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace Z] [CAT Z]

private theorem support (S : Set (E × ℝ)) (hn : S.Nonempty) (hs : Convex ℝ S)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ S, ∀ y ∈ S, x.2-y.2 ≤ d * dist x.1 y.1) :
    ∃ q : E, ‖q‖ ≤ d ∧ ∀ x ∈ S, ∀ y ∈ S, ⟪q,x.1-y.1⟫ = x.2-y.2 := by
  let U : Set (E × ℝ) := {x | d * ‖x.1‖ < x.2}
  have op : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have cv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change d * ‖x.1‖ < x.2 at hx
    change d * ‖y.1‖ < y.2 at hy
    change d * ‖a • x.1 + b • y.1‖ < a*x.2+b*y.2
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hd).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    rcases ha.eq_or_lt with rfl|ha'
    · simp [show b=1 by linarith,hy]
    linear_combination a * hx + b * (le_of_lt hy)
  have disj : Disjoint U (S-S) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x,hx',y,hy,rfl⟩
    exact (show x.2-y.2 ≤ d*‖x.1-y.1‖ by simpa [dist_eq_norm] using h x hx' y hy).not_gt hx
  obtain ⟨f,a,hlt,hge⟩ := geometric_hahn_banach_open cv op (hs.sub hs) disj
  let c := -f (0,1)
  have an : a ≤ 0 := by
    obtain ⟨x,hx⟩ := hn
    simpa using hge (x-x) ⟨x,hx,x,hx,rfl⟩
  have cpos : 0 < c := neg_pos.mpr ((hlt (0,1) (by simp [U])).trans_le an)
  let L := c⁻¹ • f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let q := (InnerProductSpace.toDual ℝ E).symm L
  have ff (x : E × ℝ) : f x = c*(⟪q,x.1⟫-x.2) := by
    have : f x = f (x.1,0) + x.2 * f (0,1) := by
      rw [←smul_eq_mul,←map_smul,←map_add]; simp
    rw [this, InnerProductSpace.toDual_symm_apply]
    change f (x.1,0) + _ = c*(c⁻¹*f (x.1,0) - x.2)
    rw [mul_sub,mul_inv_cancel_left₀ cpos.ne']
    dsimp [c]
    ring
  have az : a = 0 := by
    refine le_antisymm an (not_lt.mp ?_)
    intro an'
    have := hlt (0,-a/c) (by simpa [U] using div_pos (neg_pos.mpr an') cpos)
    rw [ff] at this
    simp [mul_div_cancel₀ _ cpos.ne'] at this
  refine ⟨q,not_lt.mp ?_,?_⟩
  · intro k
    have := hlt (q,‖q‖^2) (show d*‖q‖ < ‖q‖^2 by nlinarith)
    simp [ff,az] at this
  intro x hx y hy
  have e : f (x-y) = 0 := by
    have := hge _ ⟨x,hx,y,hy,rfl⟩
    have := hge (-(x-y)) (by rw [neg_sub]; exact ⟨y,hy,x,hx,rfl⟩)
    rw [map_neg] at this
    linarith
  rw [ff] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left cpos.ne')


variable {S : Set E} {f : E → Z} {y : Z}
  (s0 : (0:E) ∈ S) (sc : Convex ℝ S)
  (iso : ∀ x ∈ S, ∀ z ∈ S, dist (f x) (f z) = dist x z)
  (exact' : ∀ x ∈ S, ∀ z ∈ S, ∀ (u v : Z) (t : ℝ),
    Between (f x) (f z) u t → Between (f x) y v t →
    dist u v = t * dist (f z) y)

include s0 sc iso exact'

private theorem coords :
    ∃ (j : E →ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (w : WithLp 2 (E × ℝ)),
    ∀ x ∈ S, dist (f x) y = dist (j x) w := by
  let d := dist (f 0) y
  let g (x : E) := (d^2 + ‖x‖^2 - dist (f x) y ^ 2) / 2
  let p (x : E) := (x, g x)
  have conv : Convex ℝ (p '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ a t ha ht hat
    obtain rfl : a = 1 - t := by linarith
    have ht' : t ∈ Set.Icc 0 1 := ⟨ht,sub_nonneg.mp ha⟩
    let r := mix x z t
    have hr : r ∈ S := sc hx hz ha ht hat
    have h : Between (f x) (f z) (f r) t := by
      have br := mix_between x z ht'
      refine ⟨ht',?_,?_⟩
      · rw [iso x hx r hr,iso x hx z hz]; exact br.left
      · rw [iso r hr z hz,iso x hx z hz]; exact br.right
    obtain ⟨v,k⟩ := CAT.exists_between (f x) y ht'
    refine ⟨r,hr,Prod.ext rfl ?_⟩
    change g r = (1-t) * g x + t * g z
    have ns := mix_sq x z 0 t
    simp only [dist_zero_right] at ns
    dsimp only [g]
    rw [ns,h.sq_exact k (exact' x hx z hz _ _ _ h k),iso x hx z hz]
    ring
  have lip : ∀ a ∈ p '' S, ∀ b ∈ p '' S, a.2-b.2 ≤ d * dist a.1 b.1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    have h := CAT.quad (f x) (f z) (f 0) y
    rw [iso x hx 0 s0,iso z hz 0 s0,iso x hx z hz,dist_zero_right,dist_zero_right] at h
    dsimp [p,g,d]
    linear_combination h / 2
  have hd : 0 ≤ d := dist_nonneg
  obtain ⟨q,hq,h⟩ := support _ ((Set.nonempty_of_mem s0).image _) conv hd lip
  let j : E →ₗᵢ[ℝ] WithLp 2 (E × ℝ) :=
    { toFun := fun x => WithLp.toLp 2 (x,0)
      map_add' := by intros; apply WithLp.ofLp_injective; ext <;> simp
      map_smul' := by intros; apply WithLp.ofLp_injective; ext <;> simp
      norm_map' := by intros; simp }
  refine ⟨j,WithLp.toLp 2 (q,Real.sqrt (d^2-‖q‖^2)),?_⟩
  intro x hx
  have e := h _ (Set.mem_image_of_mem p hx) _ (Set.mem_image_of_mem p s0)
  change ⟪q,x-0⟫ = g x - g 0 at e
  rw [sub_zero, show g 0=0 by simp [g,d], sub_zero] at e
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_comm (j x), WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  change _ = dist q x ^ 2 + dist (Real.sqrt (d^2-‖q‖^2)) 0 ^ 2
  have bnd := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hd).mpr hq)
  rw [dist_zero_right,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt bnd,
    dist_eq_norm q x,norm_sub_sq_real,e]
  dsimp only [g]
  ring

/-- A further point joins the Euclidean patch when distances are scaled
exactly by homotheties with patch centers. -/
public theorem enlarge :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F)
      (j : E →ₗᵢ[ℝ] F) (B : Set F) (g : F → Z),
      Convex ℝ B ∧
      (∀ x ∈ S, j x ∈ B ∧ g (j x) = f x) ∧ y ∈ g '' B ∧
      ∀ x ∈ B, ∀ z ∈ B, dist (g x) (g z) = dist x z := by
  classical
  let F := WithLp 2 (E × ℝ)
  obtain ⟨j,w,h⟩ := coords s0 sc iso exact'
  let B := convexJoin ℝ (j '' S) {w}
  have cross (x) (hx : x ∈ S) (z) (hz : z ∈ S) (t v)
      (hv : Between (f x) y v t) : dist (f z) v = dist (j z) (mix (j x) w t) := by
    obtain ⟨u,hu⟩ := CAT.exists_between (f x) (f z) hv.ht
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have eq : dist v u = t * dist y (f z) := by
      rw [dist_comm,dist_comm y, exact' x hx z hz _ _ _ hu hv]
    rw [dist_comm,dist_comm (j z),hv.sq_exact hu eq,mix_sq,
      iso x hx z hz,j.dist_map,h x hx,
      dist_comm y,dist_comm w,h z hz]
  let P (b : F) (v : Z) :=
    ∃ x ∈ S, ∃ t, Between (f x) y v t ∧ mix (j x) w t = b
  have isoP : ∀ b v, P b v → ∀ c u, P c u → dist v u = dist b c := by
    rintro _ v ⟨x,hx,t,hv,rfl⟩ _ u ⟨z,hz,r,hu,rfl⟩
    exact hv.dist_eq _ _ _ hu (h x hx) (h z hz) (by rw [iso x hx z hz,j.dist_map])
      (cross z hz x hx _ _ hu) (cross x hx z hz _ _ hv)
  have mem (b v) (h : P b v) : b ∈ B := by
    rcases h with ⟨x,hx,t,hv,rfl⟩
    exact mem_convexJoin.mpr ⟨j x,⟨x,hx,rfl⟩,w,rfl,
      1-t,t,sub_nonneg.mpr hv.ht.2,hv.ht.1,sub_add_cancel _ _,rfl⟩
  have has (b : F) : ∃ v, b ∈ B → P b v := by
    by_cases hb : b ∈ B
    · obtain ⟨_,⟨x,hx,rfl⟩,_,rfl,a,t,ha,ht,hat,rfl⟩ := mem_convexJoin.mp hb
      obtain rfl : a = 1-t := by linarith
      obtain ⟨v,hv⟩ := CAT.exists_between (f x) y ⟨ht,sub_nonneg.mp ha⟩
      exact ⟨v,fun _ => ⟨x,hx,t,hv,rfl⟩⟩
    exact ⟨y,fun k => (hb k).elim⟩
  choose g hg using has
  have uniq (b v) (h : P b v) : b ∈ B ∧ g b = v :=
    ⟨mem _ _ h,dist_eq_zero.mp (by rw [isoP _ _ (hg _ (mem _ _ h)) _ _ h,dist_self])⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,j,B,g,
    (sc.linear_image j.toLinearMap).convexJoin (convex_singleton _),?_,?_,?_⟩
  · exact fun x hx => uniq _ _ ⟨x,hx,0,⟨by simp,by simp,by simp⟩,by simp [mix]⟩
  · exact ⟨w,uniq w y ⟨0,s0,1,⟨by simp,by simp,by simp⟩,by simp [mix]⟩⟩
  · exact fun a ha b hb => isoP a _ (hg _ ha) b _ (hg _ hb)

end OAI.NumberTheory.Langlands.Tensor.Branching
