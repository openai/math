module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Packet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Petal

/-!
# Orthogonal cog

Restriction to the Hilbert span of angular ranges. Orthogonal pair separation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace

variable {G A : Type} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {J : Wheel G V}

lemma angular_central [IsCompactLie G] (h : Angular J) {x} (hx : Central x) : J x = 0 := by
  have e := h.bracket (stdOrthonormalBasis ℝ (LieAlg G)) x
  simp only [← LieAlg.inner_lie,hx _,inner_zero_left,zero_smul,Finset.sum_const_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

/-- If another skew operator is orthogonal to each component of an
angular tuple on each velocity, then their products vanish. -/
lemma angular_mul_zero (h : Angular J) (B : V →L[ℝ] V)
    (s : ∀ v w, ⟪B v,w⟫ = -⟪v,B w⟫)
    (p : ∀ x v, ⟪J x v, B v⟫ = 0)
    (x) : B * J x = 0 := by
  have anti y : B * J y = -(J y * B) := by
    apply ContinuousLinearMap.ext
    intro v
    change B (J y v) = -(J y (B v))
    apply ext_inner_right ℝ
    intro w
    have k := p y (v+w)
    rw [map_add,map_add,inner_add_left, inner_add_right, inner_add_right,p,p,zero_add,add_zero] at k
    rw [s,inner_neg_left,h.skew y (B v),real_inner_comm (J y w) (B v)]
    linarith
  have comm y z : B * (J y * J z) = J y * J z * B := by
    rw [← mul_assoc, anti,neg_mul,mul_assoc,anti,mul_neg,neg_neg,mul_assoc]
  have k : B * J x = J x * B := by
    apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
    beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, h.bracket (stdOrthonormalBasis ℝ (LieAlg G)) x]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,comm]
  suffices (2:ℝ) • (B * J x) = 0 from
    (smul_eq_zero.mp this).resolve_left (by norm_num)
  rw [two_smul]
  nth_rw 1 [anti]
  rw [k,neg_add_cancel]

variable (J)

/-- Closed span of ranges. -/
def cog : Submodule ℝ V :=
  (Submodule.span ℝ {w | ∃ x v, J x v = w}).topologicalClosure

instance [CompleteSpace V] : CompleteSpace (cog J) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma cog_mem (x v) : J x v ∈ cog J :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨x,v,rfl⟩)

def cogWheel : Wheel G (cog J) where
  toFun x := (J x).restrict (fun v _ => cog_mem J x v)
  map_add' x y := by
    refine ContinuousLinearMap.ext (fun v => Subtype.ext ?_)
    change J (x+y) _ = _
    rw [map_add]
    rfl
  map_smul' r x := by
    refine ContinuousLinearMap.ext (fun v => Subtype.ext ?_)
    change J (r • x) _ = _
    rw [map_smul]
    rfl

@[simp] lemma cogWheel_val (x v) : (cogWheel J x v).val = J x v := rfl

variable {J}

lemma angular_cog (h : Angular J) : Angular (cogWheel J) where
  skew _ _ _ := h.skew _ _ _
  bracket b x := by
    refine ContinuousLinearMap.ext (fun v => Subtype.ext ?_)
    change (2:ℝ) • J x (v:V) = _
    have k := DFunLike.congr_fun (h.bracket b x) (v:V)
    refine k.trans ?_
    simp only [sum_apply, Submodule.coe_sum]
    rfl

lemma cogWheel_ne (h : Angular J) (n : J ≠ 0) : cogWheel J ≠ 0 := by
  intro e
  apply n
  refine LinearMap.ext (fun x => ContinuousLinearMap.ext (fun v => ?_))
  let w : cog J := ⟨_,cog_mem J x v⟩
  have k : cogWheel J x w = 0 := by rw [e]; rfl
  have hv : J x (J x v) = 0 := congrArg Subtype.val k
  change J x v = 0
  rw [← inner_self_eq_zero (𝕜 := ℝ), h.skew, hv,inner_zero_right,neg_zero]

lemma cog_nontrivial (n : J ≠ 0) : Nontrivial (cog J) := by
  by_contra! s
  apply n
  refine LinearMap.ext (fun x => ContinuousLinearMap.ext (fun v => ?_))
  exact congrArg Subtype.val (Subsingleton.elim (⟨_,cog_mem J x v⟩ : cog J) 0)

lemma cog_kill (B : V →L[ℝ] V) (h : ∀ x, B * J x = 0) {v} (hv : v ∈ cog J) : B v = 0 := by
  suffices cog J ≤ B.ker from this hv
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) B.isClosed_ker
  rintro _ ⟨x,w,rfl⟩
  exact DFunLike.congr_fun (h x) w

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
