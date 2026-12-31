module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Stage

/-!
# Hessian of a strut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}

variable {i j : Vertex} {d : Stage G → ℝ}

/-- Hessian form. -/
structure Bends (B : Belt (Stage G)) (d : Stage G → ℝ) (i j : Vertex)
    (H : LieAlg G →ₗ[ℝ] LieAlg G) : Prop where
  sym : H.IsSymmetric
  two (u v) :
    crank B (crank B d) 0 u v =
      refR j * (u j).1 * (v j).1 - refR i * (u i).1 * (v i).1 +
      ⟪H ((u j).2 - (u i).2), (v j).2 - (v i).2⟫

private lemma factor (L : Stage G →L[ℝ] Stage G →L[ℝ] ℝ)
    (sym : ∀ x y, L x y = L y x) (n : i ≠ j)
    (flat : ∀ x, (x i).2 = (x j).2 → L x = 0) :
    ∃ H : LieAlg G →ₗ[ℝ] LieAlg G, H.IsSymmetric ∧
      ∀ x y, L x y = ⟪H ((x j).2 - (x i).2), (y j).2 - (y i).2⟫ := by
  let a := angleEmbed G j
  let F z := (L (a z)).comp a
  let e := InnerProductSpace.toDual ℝ (LieAlg G)
  let f z := e.symm (F z)
  have k z t : ⟪f z,t⟫ = F t z :=
    (DFunLike.congr_fun (e.apply_symm_apply _) t).trans (sym ..)
  let H : LieAlg G →ₗ[ℝ] LieAlg G := {
    toFun := f
    map_add' _ _ := ext_inner_right ℝ (fun _ => by rw [inner_add_left,k,k,k,map_add])
    map_smul' _ _ := ext_inner_right ℝ (fun _ => by
      rw [real_inner_smul_left,k,k,map_smul]; rfl) }
  have e z t : ⟪H z,t⟫ = L (a t) (a z) := k z t
  have q (x : Stage G) : L (a ((x j).2 - (x i).2)) = L x := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    apply flat
    simp [a,angleEmbed_apply,n]
  refine ⟨H,fun z t => ?_,fun x y => ?_⟩
  · rw [e,real_inner_comm (H t), e,sym]
  · rw [e,q,sym y,q]

/-- excess over Euclidean difference. -/
private def excess (i j : Vertex) (d : Stage G → ℝ) (x : Stage G) :=
  d x - (radius j x - radius i x)

private lemma valley (S : Strut B J i j d) :
    ∀ᶠ x in 𝓝 0, (x i).2 = (x j).2 → fderiv ℝ (excess i j d) x = 0 := by
  filter_upwards [S.diag, eventually_eventually_nhds.mpr S.length] with x h k e
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [k] with y l
  rw [excess,h e,sub_self]
  exact sub_nonneg.mpr l

lemma Strut.one (S : Strut B J i j d) (s : Framed B) (u) :
    crank B d 0 u = refR j * (u j).1 - refR i * (u i).1 := by
  have e : crank B (excess i j d) 0 u = 0 := by
    rw [crank_apply,(valley S).self_of_nhds rfl, zero_apply]
  unfold excess at e
  rwa [crank_sub B S.silk ((silk_radius _).sub (silk_radius _)),
    crank_sub B (silk_radius _) (silk_radius _),sub_apply,sub_apply,crank_radius s,crank_radius s,
    radius_zero,radius_zero,sub_eq_zero] at e

private lemma flat (S : Strut B J i j d) (u : Stage G) (h : (u i).2 = (u j).2) :
    fderiv ℝ (fderiv ℝ (excess i j d)) 0 u = 0 := by
  let f := fderiv ℝ (excess i j d)
  have k : Silk f 0 := (S.silk.sub ((silk_radius _).sub (silk_radius _))).slope
  let r (t : ℝ) := t • u
  have z : r 0 = 0 := zero_smul _ _
  have q : HasDerivAt r u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u
  rw [← z] at k ⊢
  refine (k.has.comp_hasDerivAt 0 q).unique ((hasDerivAt_const (0:ℝ) (0:Stage G →L[ℝ] ℝ)).congr_of_eventuallyEq ?_)
  have cr : Tendsto r (𝓝 0) (𝓝 0) := z ▸ q.continuousAt
  filter_upwards [cr.eventually (valley S)] with t e
  exact e (by simp [r,h])

lemma crank_sub₂ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Belt E} {x : E}
    {f g : E → F} (s : Silk B x) (h : Silk f x) (k : Silk g x) :
    crank B (crank B (fun y => f y - g y)) x =
      crank B (crank B f) x - crank B (crank B g) x := by
  rw [eq_sub_iff_add_eq, ← crank_add₂ s (h.sub k) k]
  simp only [sub_add_cancel]

lemma Strut.bends (S : Strut B J i j d) (s : Framed B) (n : i ≠ j) :
    ∃ H, Bends B d i j H := by
  have k : Silk (excess i j d) 0 := S.silk.sub ((silk_radius _).sub (silk_radius _))
  obtain ⟨H,sym,e⟩ := factor _ k.sym n (flat S)
  refine ⟨H,sym,fun u v => ?_⟩
  have g := crank_two s.silk k u v
  rw [(valley S).self_of_nhds rfl,zero_apply,add_zero,s.at_zero,s.at_zero,e] at g
  unfold excess at g
  rw [crank_sub₂ s.silk S.silk ((silk_radius _).sub (silk_radius _)),
    crank_sub₂ s.silk (silk_radius _) (silk_radius _)] at g
  simp only [sub_apply, crank_radius₂ s] at g
  exact (sub_eq_iff_eq_add'.mp g)

lemma Strut.warm (S : Strut B J i j d) (s : Framed B) (ij : i < j) (g : G) :
    ∀ᶠ x in 𝓝 0, 0 < d x ∧ ∀ v,
      d x * gen B x (axis G) (cord (yaw J g) v) (drift G v) d =
        2 * ‖gleam B x (axis G) (cord (yaw J g) v) d‖^2 := by
  have z : 0 < d 0 := by rw [S.zero]; exact sub_pos.mpr (refR_mono ij)
  filter_upwards [S.heat g,s.silk.near,S.silk.near,S.silk.cont.eventually (lt_mem_nhds z)]
    with x a b k p
  have nx := (show 0 < d x from p).ne'
  refine ⟨p,fun v => gen_harmonic _ _ _ b k (k.inv nx) ?_ (a v)⟩
  filter_upwards [k.cont.eventually_ne nx] with y ny using mul_inv_cancel₀ ny

def gap (i j : Vertex) : ℝ := (refR i)⁻¹ - (refR j)⁻¹

private lemma first_charge (S : Strut B J 0 1 d) (s : Framed B)
    {H} (p : Bends B d 0 1 H) (v : V) :
    let w := Pi.single (0:Vertex) v
    gen B 0 (axis G) (cord J w) (drift G w) d =
    (-2)*‖v‖^2 + ∑ i, ∑ j,
      ⟪J (axes G i) v,J (axes G j) v⟫ * ⟪H (axes G i),axes G j⟫ := by
  intro w
  have e : crank B d 0 (drift G w) = -‖v‖^2 := by
    rw [S.one s]
    simp [drift,w,refR]
  let t := crank B (crank B d) 0
  let f (i j : Index G) := ⟪cord J w i,cord J w j⟫ • t (axis G i) (axis G j)
  have n (i) (hi : i ≠ 0) (l) : cord J w (i,l) = 0 := by simp [cord,w,hi]
  have k : ∑ i, ∑ j, f i j = ∑ l, ∑ m, f (0,l) (0,m) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0:Vertex)]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Fintype.sum_prod_type,Finset.sum_eq_single (0:Vertex)]
      · intro j _ h
        simp [f,n j h]
      · simp
    · intro i _ h
      simp [f,n i h]
    · simp
  change crank B d 0 _ + (∑ i, ∑ j, f i j) = _
  rw [e,k]
  simp [Fintype.sum_option,f,t,p.two,w,cord,refR]
  ring

lemma Strut.charge (S : Strut B J 0 1 d) (s : Framed B)
    (e : yaw J 1 = J) {H} (p : Bends B d 0 1 H) (v : V) :
    ∑ i, ∑ j, ⟪J (axes G i) v,J (axes G j) v⟫ *
      ⟪(gap 0 1 • H) (axes G i),axes G j⟫ = 2 * ‖v‖^2 := by
  let w : Vertex → V := Pi.single 0 v
  have h : gleam B 0 (axis G) (cord J w) d = -v := by
    refine ext_inner_right ℝ (fun u => ?_)
    rw [gleam_velocity,S.one s,cord_velocity,cord_velocity,inner_neg_left,real_inner_comm u v]
    simp [w,refR]
  have a := (S.warm s (by decide) 1).self_of_nhds.2 w
  have b := first_charge S s p v
  dsimp only at b
  have d0 : d 0 = 1 := by rw [S.zero]; norm_num [refR]
  change gen B 0 (axis G) (cord J w) (drift G w) d = _ at b
  rw [e,b,h,norm_neg,d0] at a
  simp only [LinearMap.smul_apply,real_inner_smul_left,mul_left_comm _ (gap 0 1), ← Finset.mul_sum]
  rw [show gap 0 1 = 1/2 by norm_num [gap,refR]]
  linear_combination a/2

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
