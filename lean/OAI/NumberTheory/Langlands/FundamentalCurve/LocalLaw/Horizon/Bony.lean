module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Generator
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Propagation in the vanishing ideal

Barrier argument for the degenerate elliptic generator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma second_one {f : ℝ → ℝ} (c : ContinuousAt f 0) (m : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! n
  have p := isLocalMax_of_deriv_deriv_neg n m.deriv_eq_zero c
  have e : f =ᶠ[𝓝 0] fun _ => f 0 :=
    (p.and m).mono fun _ a => le_antisymm a.1 a.2
  rw [e.deriv.deriv.eq_of_nhds] at n
  simp at n

variable {f : E → ℝ} {x : E}

lemma second_nonneg (h : Silk f x) (m : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let r (t : ℝ) := x + t • v
  have i : r 0 = x := by simp [r]
  rw [← i] at h m ⊢
  have d t : HasDerivAt r v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have c := (d 0).continuousAt
  have p := second_one (h.cont.comp c) (c.eventually m)
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have e : deriv (f ∘ r) =ᶠ[𝓝 0] L ∘ fderiv ℝ f ∘ r := by
    filter_upwards [c.eventually h.near] with t ht
    exact (ht.has.comp_hasDerivAt t (d t)).deriv
  rw [e.deriv.eq_of_nhds,
    (L.hasFDerivAt.comp_hasDerivAt _ (h.slope.has.comp_hasDerivAt 0 (d 0))).deriv] at p
  exact p

private lemma gram_pos (u : ι → E) (z : ι → V) (L : E →L[ℝ] E →L[ℝ] ℝ)
    (pos : ∀ x, 0 ≤ L x x) :
    0 ≤ ∑ i, ∑ j, ⟪z i,z j⟫ • L (u i) (u j) := by
  let U := Submodule.span ℝ (range z)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite _ (finite_range z)
  let b := stdOrthonormalBasis ℝ U
  let y i : U := ⟨z i,Submodule.subset_span (mem_range_self _)⟩
  have e i j : ⟪z i,z j⟫ = ∑ k, ⟪y i,b k⟫ * ⟪y j,b k⟫ :=
    (b.sum_inner_mul_inner (y i) (y j)).symm.trans
      (Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm (y j)])
  simp only [e,Finset.sum_smul]
  conv_rhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg (fun k _ => ?_)
  let w := ∑ i, ⟪y i,b k⟫ • u i
  refine (pos w).trans_eq ?_
  unfold w
  rw [map_sum L, sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul L,smul_apply,map_smul,smul_smul])

variable {B : Belt E}

lemma gen_min (u : ι → E) (z : ι → V) (d : E)
    (s : Silk B x) (h : Silk f x) (m : IsLocalMin f x) :
    0 ≤ gen B x u z d f := by
  unfold gen
  rw [crank_apply,m.fderiv_eq_zero,zero_apply,zero_add]
  refine gram_pos u z _ (fun v => ?_)
  rw [crank_two s h,m.fderiv_eq_zero,zero_apply,add_zero]
  exact second_nonneg h m _

lemma gen_cont (u : ι → E) {z : E → ι → V} {d : E → E}
    (cz : ∀ i, ContinuousAt (fun y => z y i) x) (cd : ContinuousAt d x)
    (s : Silk B x) (h : Silk f x) :
    ContinuousAt (fun y => gen B y u (z y) (d y) f) x := by
  unfold gen
  refine ((h.crank s).cont.clm_apply cd).add ?_
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  refine ((cz i).inner (cz j)).tendsto.smul ?_
  exact (((h.crank s).crank s).cont.clm_apply continuousAt_const).clm_apply continuousAt_const

variable [FiniteDimensional ℝ E]

private lemma penalty (x : E) :
    ∃ p : E → ℝ, Silk p x ∧ p x = 0 ∧ ∀ y, y ≠ x → 0 < p y := by
  let L := (Module.finBasis ℝ E).equivFun
  let f i y := L (y-x) i
  have s i : Silk (f i) x := silk_of
    (((LinearMap.proj i).comp L.toLinearMap).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  refine ⟨fun y => ∑ i, f i y * f i y, silk_sum (fun i => (s i).mul (s i)), ?_, ?_⟩
  · simp [f]
  · intro y n
    obtain ⟨i,hi⟩ : ∃ i, f i y ≠ 0 := by
      by_contra! h
      exact n (sub_eq_zero.mp (L.injective (by rw [map_zero]; exact funext h)))
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma weight {K : Set E} (hK : IsCompact K) {f g : E → ℝ}
    (cf : ContinuousOn f K) (cg : ContinuousOn g K)
    (n : ∀ x ∈ K, 0 ≤ f x)
    (h : ∀ x ∈ K, f x = 0 → g x < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε * g x < f x := by
  obtain ⟨δ,p,k⟩ := hK.exists_forall_le' (cf.sup cg.neg) (a:=0) (fun x hx => by
    rcases (n x hx).eq_or_lt with e|e
    · exact (neg_pos.mpr (h x hx e.symm)).trans_le (le_max_right ..)
    · exact e.trans_le (le_max_left ..))
  obtain ⟨M,b⟩ := (hK.image_of_continuousOn cg).bddAbove
  let C := max 0 M + 1
  have cp : 0 < C := by unfold C; positivity
  refine ⟨δ/C,div_pos p cp,fun x hx => ?_⟩
  rcases le_max_iff.mp (k x hx) with l|l
  · have : g x < C := lt_add_of_le_of_pos
      ((b (mem_image_of_mem g hx)).trans (le_max_right ..)) zero_lt_one
    exact (mul_lt_mul_of_pos_left this (div_pos p cp)).trans_le
      (by rw [div_mul_cancel₀ _ cp.ne'];exact l)
  · exact (mul_neg_of_pos_of_neg (div_pos p cp)
      (neg_pos.mp (p.trans_le l))).trans_le (n x hx)

open Metric

variable {u : ι → E} {z : E → ι → V} {d : E → E}

private lemma barrier (s : Silk B x) (cf : Silk f x)
    (xf : f x = 0) (nn : ∀ᶠ y in 𝓝 x, 0 ≤ f y)
    (neg : ∀ᶠ y in 𝓝 x, gen B y u (z y) (d y) f ≤ 0)
    {g : E → ℝ} (cg : Silk g x) (xg : g x = 0)
    (lo : ∀ᶠ y in 𝓝 x, y ≠ x → f y = 0 → g y < 0)
    (pos : ∀ᶠ y in 𝓝 x, 0 < gen B y u (z y) (d y) g) :
    False := by
  obtain ⟨r,rp,a⟩ := nhds_basis_closedBall.mem_iff.mp
    (s.near.and (cf.near.and (cg.near.and (nn.and (lo.and (neg.and pos))))))
  have F : ContinuousOn f (closedBall x r) := fun _ h => (a h).2.1.cont.continuousWithinAt
  have G : ContinuousOn g (closedBall x r) := fun _ h => (a h).2.2.1.cont.continuousWithinAt
  have sub : sphere x r ⊆ closedBall x r := fun _ h => le_of_eq h
  obtain ⟨ε,p,h⟩ := weight (isCompact_sphere x r) (F.mono sub) (G.mono sub)
    (fun _ k => (a (sub k)).2.2.2.1) (fun y k =>
      (a (sub k)).2.2.2.2.1 (dist_pos.mp (rp.trans_eq (mem_sphere.mp k).symm)))
  have xk := mem_closedBall_self (x:=x) rp.le
  obtain ⟨y,yk,m⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,xk⟩
    (show ContinuousOn (fun y => f y - ε*g y) _ from F.sub (continuousOn_const.mul G))
  have inner : y ∈ ball x r := by
    rcases (mem_closedBall.mp yk).eq_or_lt with l|l
    · have := show f y - ε*g y ≤ f x - ε*g x from m xk
      rw [xf,xg,mul_zero,sub_zero,sub_nonpos] at this
      exact ((h y l).not_ge this).elim
    exact l
  obtain ⟨sy,fy,gy,_,_,n,q⟩ := a yk
  have sg : Silk (fun y => ε*g y) y := silk_const.mul gy
  have t := gen_min u (z y) (d y) sy (fy.sub sg) (m.isLocalMin
    (mem_of_superset (isOpen_ball.mem_nhds inner) ball_subset_closedBall))
  rw [gen_sub _ _ _ sy fy sg, gen_scale _ _ _ sy gy, sub_nonneg] at t
  exact (mul_pos p q).not_ge (t.trans n)

/-- Horizontal gradient kills any smooth function vanishing on
the local zero set of a nonnegative supersolution. -/
lemma bony (s : Silk B x) (cf : Silk f x)
    (xf : f x = 0) (nn : ∀ᶠ y in 𝓝 x, 0 ≤ f y)
    (cz : ∀ i, ContinuousAt (fun y => z y i) x) (cd : ContinuousAt d x)
    (neg : ∀ᶠ y in 𝓝 x, gen B y u (z y) (d y) f ≤ 0)
    {h : E → ℝ} (ch : Silk h x)
    (null : ∀ᶠ y in 𝓝 x, f y = 0 → h y = 0) :
    gleam B x u (z x) h = 0 := by
  by_contra n
  have xh := null.self_of_nhds xf
  obtain ⟨p,sp,xp,hp⟩ := penalty x
  let L := gen B x u (z x) (d x) (F:=ℝ)
  have k : 0 < L (fun y => h y * h y) := by
    unfold L
    rw [gen_mul_real _ _ _ s ch ch,xh,mul_zero,zero_mul,zero_add,zero_add,
      real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨M,l⟩ := exists_gt (L p / L (fun y => h y * h y))
  have sg := (silk_const (c:=M)).mul (ch.mul ch)
  refine barrier s cf xf nn neg (sg.sub sp) (by simp [xh,xp]) ?_ ?_
  · filter_upwards [null] with y a b c
    simp [a c,hp y b]
  · refine (gen_cont u cz cd s (sg.sub sp)).eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [gen_sub _ _ _ s sg sp, gen_scale _ _ _ s (ch.mul ch)]
    exact sub_pos.mpr ((div_lt_iff₀ k).mp l)

/-- Tangency in the ideal of the zero set. -/
structure Glides (B : Belt E) (f : E → ℝ) (x : E) (X : E → E) : Prop where
  silk : Silk X x
  tangent (h : E → ℝ) (s : Silk h x) (n : ∀ᶠ y in 𝓝 x, f y = 0 → h y = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 → crank B h y (X y) = 0

variable {X Y : E → E} {h : E → ℝ}

lemma glides (s : Silk B x) (cf : Silk f x)
    (nn : ∀ᶠ y in 𝓝 x, 0 ≤ f y) (w : V)
    (cz : ∀ᶠ y in 𝓝 x, ∀ i, ContinuousAt (fun t => z t i) y)
    (cd : ∀ᶠ y in 𝓝 x, ContinuousAt d y)
    (neg : ∀ᶠ y in 𝓝 x, gen B y u (z y) (d y) f ≤ 0)
    (sx : Silk X x) (eq : ∀ᶠ y in 𝓝 x, f y = 0 → X y = velocity u (z y) w) :
    Glides B f x X := by
  refine ⟨sx,fun h sh n => ?_⟩
  filter_upwards [s.near,cf.near, eventually_eventually_nhds.mpr nn,cz,cd,
    eventually_eventually_nhds.mpr neg, sh.near, eventually_eventually_nhds.mpr n, eq]
      with y s f p a b k c m e l
  rw [e l, ← gleam_velocity, bony s f l p a b k c m, inner_zero_left]

/-- Frame defect at x. -/
def twist (B : Belt E) (x u v : E) : E :=
  crank B B x u v - crank B B x v u

omit [FiniteDimensional ℝ E] in
lemma Glides.curl (a : Glides B f x X) (b : Glides B f x Y)
    (s : Silk B x) (id : ∀ u, B x u = u) (fx : f x = 0)
    (sh : Silk h x) (n : ∀ᶠ y in 𝓝 x, f y = 0 → h y = 0) :
    crank B h x (crank B Y x (X x) - crank B X x (Y x) + twist B x (X x) (Y x)) = 0 := by
  have e := (a.tangent _ ((sh.crank s).act b.silk) (b.tangent _ sh n)).self_of_nhds fx
  have g := (b.tangent _ ((sh.crank s).act a.silk) (a.tangent _ sh n)).self_of_nhds fx
  rw [crank_act B (sh.crank s) b.silk] at e
  rw [crank_act B (sh.crank s) a.silk] at g
  rw [map_add,map_sub,crank_apply _ _ _ (twist ..),id,twist,← crank_swap s sh]
  linear_combination e - g

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
