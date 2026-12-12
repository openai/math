module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EdgeDLog
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Wheel

/-!
# Building cycle models: dlog identity

We put two calculations together:

* The cyclotomically weighted dlog of a unit can be expressed exactly
  using the Kronecker function and its derivative (`EdgeDLog`).
* A wheel configuration of Kronecker functions gives a high derivative
  of Weierstrass P; a determinant formula (`Wheel`).

Then specialize the latter derivative at torsion points. We carry along
the regularization for the case m=0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
namespace Wheel

open Filter Topology UpperHalfPlane PeriodPair AlgebraicGeometry

local notation "ω" => tatePeriod

variable {m M : ℕ}

/-! ### Derivatives as Eisenstein series -/

def fac (m : ℕ) : ℂ := (m+1).factorial

lemma fac_ne (m : ℕ) : fac m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

def thetaDer (m : ℕ) (r : ZMod M) (z : ℍ) : ℂ :=
  iteratedDeriv m ℘[stdPair z] (-twist r)

lemma thetaDer_sum [NeZero M] {r : ZMod M} (hr : r ≠ 0) (z : ℍ) :
    HasSum (fun l : lat z => 1 / ((l : ℂ) - -twist r) ^ (m+2) -
        (if m = 0 then 1 / (l : ℂ) ^ 2 else 0)) (thetaDer m r z / fac m) := by
  unfold thetaDer
  by_cases hm : m = 0
  · subst m
    have h (x : ℂ) : (x - -twist r)^2 = (-twist r - x)^2 := by ring
    simp only [iteratedDeriv_zero, show fac 0 = 1 by simp [fac], div_one, ite_eq_left,
      Nat.zero_add, h]
    exact hasSum_weierstrassP _ _
  rw [← weierstrassPExcept_of_notMem _ _ (off_neg (twist_off z hr)),
    iteratedDeriv_weierstrassPExcept_self, ite_eq_right hm,
    ← fac, mul_div_cancel_left₀ _ (fac_ne m)]
  simp only [ite_eq_right hm, sub_zero, one_div]
  exact hasSum_sumInvPow _ _ (by omega)

lemma eis_eq [NeZero M] {r s : ZMod M} (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    Rankin.eis m r s z = (thetaDer m r z - thetaDer m s z) / fac m := by
  let e := (finTwoArrowEquiv ℤ).symm.trans (latEquiv z)
  have h := e.hasSum_iff.mpr ((thetaDer_sum (m := m) hr z).sub (thetaDer_sum (m := m) hs z))
  simp only [Function.comp_def, sub_sub_sub_cancel_right, sub_neg_eq_add,
    e, Equiv.trans_apply, latEquiv_apply] at h
  rw [sub_div]
  exact h.tsum_eq

/-! ### Unit data -/

def pre (σ : Index m) : ℂ := -(fac m)⁻¹ / (minor σ).det

lemma pre_fixed (σ : Index m) (τ : ℂ ≃+* ℂ) : τ (pre σ) = pre σ := by
  simp [pre, fac, minor_fixed]

variable (S : CurvePackage M) (d : S.C.Law) (R : ∀ b, S.Regularize b)

def unitEdge (m : ℕ) (b : ZMod M) : S.E.Raw :=
  if m = 0 then S.π.rawMap (R b).val else S.unitEdge d b

def data : EdgeData (S.model d) where
  edge := unitEdge S d R
  edge_unit m b x hx := by
    unfold unitEdge
    split
    · exact ⟨.map _ _ ((R b).reg _ trivial), ((R b).unit (S.π x)).map (S.π.stalkMap x).hom⟩
    · exact S.unitEdge_unit d b x (hx.resolve_left (by assumption))
  tail i := tail i.1
  tail_ne hm i := tail_ne hm i.1
  coef r i := pre i.1 * ∏ k, weight r (i.2 k)
  coef_galois τ a ha r i := by
    have := S.neZero
    simp only [map_mul, map_prod, pre_fixed, weight_galois τ a ha]

def valEdge (σ : Index m) (i : Node m) (b : ZMod M) (p : Node m → ℂ) : ℂ :=
  (S.e (ofComplex (p 0)) (edge (vertex p) σ i)).eval (unitEdge S d R m b)

def dVal (p : Node m → ℂ) (σ : Index m) (i : Node m) (b : ZMod M) (v : Node m → ℂ) : ℂ :=
  fderiv ℂ (valEdge S d R σ i b) p v / valEdge S d R σ i b p

def vertexL (i : Node m) : (Node m → ℂ) →L[ℂ] ℂ :=
  if i = 0 then 0 else ContinuousLinearMap.proj i

lemma vertexL_apply (i : Node m) (p : Node m → ℂ) : vertexL i p = vertex p i := by
  unfold vertexL vertex
  split <;> rfl

def shift (σ : Index m) (i : Node m) : (Node m → ℂ) →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.proj 0).prod (vertexL i - vertexL (tail σ i))

lemma shift_apply (σ : Index m) (i : Node m) (p : Node m → ℂ) :
    shift σ i p = (p 0, edge (vertex p) σ i) := by
  simp [shift, vertexL_apply, edge]

lemma edge_zero (hm : m = 0) (σ : Index m) (i : Node m) (x : Node m → ℂ) :
    edge x σ i = 0 := by subst m; simp [edge, tail]

def interp (m : ℕ) (b : ZMod M) : ℂ × ℂ → ℂ :=
  if m = 0 then (R b).G else S.H b

variable {p : Node m → ℂ} {z : ℍ}

lemma valEdge_eq (hz : p 0 = (z : ℂ)) (σ : Index m) (i : Node m) (b : ZMod M) :
    valEdge S d R σ i b p = interp S R m b (shift σ i p) := by
  rw [valEdge, shift_apply, hz, ofComplex_apply, unitEdge, interp]
  split
  · rw [← Scheme.pt.eval_pt, S.e_base, edge_zero (by assumption), (R b).G_base]
  · exact S.eval_unitEdge d b z _

lemma dVal_eq (hz : p 0 = (z : ℂ)) (hx : Good z (vertex p))
    (σ : Index m) (i : Node m) (b : ZMod M) (v : Node m → ℂ) :
    dVal S d R p σ i b v =
      D (interp S R m b) (z, edge (vertex p) σ i) (v 0, edge (vertex v) σ i) := by
  have ha : AnalyticAt ℂ (interp S R m b) (shift σ i p) := by
    rw [interp, shift_apply, hz]
    split
    · rw [edge_zero (by assumption)]
      exact (R b).analytic z
    · exact S.H_ana b (hx.off (by assumption) σ i)
  have he : valEdge S d R σ i b =ᶠ[𝓝 p] interp S R m b ∘ shift σ i := by
    have hc : ContinuousAt (fun q : Node m → ℂ => (q 0).im) p :=
      (Complex.continuous_im.comp (continuous_apply _)).continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds (show 0 < (p 0).im by simp [hz, z.im_pos]))] with q hq
    exact valEdge_eq S d R (z := ⟨_,hq⟩) rfl σ i b
  rw [dVal, he.fderiv_eq, he.eq_of_nhds,
    (ha.differentiableAt.hasFDerivAt.comp p (shift σ i).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, Function.comp_apply, shift_apply, shift_apply, hz]
  rfl

/-! ### Row and sum formulae -/

def V (r : ZMod M) (z : ℍ) (x : Node m → ℂ) (σ : Index m) (i : Node m) : ℂ :=
  if m = 0 then ((- ℘[stdPair z] (twist r) - eta z) / ω - Dscale S z)
  else Kron.d z (edge x σ i) (twist r) / ω

def U (r : ZMod M) (z : ℍ) (x : Node m → ℂ) (σ : Index m) (i : Node m) : ℂ :=
  kron z (edge x σ i) (twist r)

def error (m : ℕ) (z : ℍ) : ℂ :=
  if m = 0 then (-eta z / ω - Dscale S z) else 0

variable {r : ZMod M}

lemma row_formula [NeZero M] (hz : p 0 = (z : ℂ)) (hx : Good z (vertex p))
    (hr : r ≠ 0) (σ : Index m) (i : Node m) (v : Node m → ℂ) :
    ∑ b, weight r b * dVal S d R p σ i b v =
      V S r z (vertex p) σ i * v 0 + U r z (vertex p) σ i * edge (vertex v) σ i := by
  simp_rw [dVal_eq S d R hz hx, interp, V]
  by_cases h : m = 0
  · simp only [ite_eq_left h, edge_zero h, mul_zero, add_zero]
    exact sum0_formula S hr R z (v 0)
  rw [add_comm (_ * v 0)]
  simp only [ite_eq_right h]
  exact sumD_formula S hr R (hx.off h σ i) _

lemma sum_variation {x : Node m → ℂ} (hx : Good z x) (hr : r ≠ 0) :
    ∑ σ, δ (V S r z x σ) (U r z x σ) =
      -(ω⁻¹) * thetaDer m r z + error S m z := by
  by_cases hm : m = 0
  · subst m
    rw [Fintype.sum_unique, δ_zero, V, error, ite_eq_left rfl, ite_eq_left rfl,
      thetaDer, iteratedDeriv_zero, weierstrassP_neg]
    ring
  have := S.neZero
  rw [error, ite_eq_right hm, add_zero, thetaDer,
    ← B_formula hm hx (off_neg (twist_off z hr)), B, Finset.mul_sum]
  simp only [neg_neg, ← δ_scale, neg_mul_neg, mul_comm (ω⁻¹)]
  unfold U V
  simp only [ite_eq_right hm, div_eq_mul_inv]

open Matrix

lemma det_sum [NeZero M] (w : ZMod M → ℂ) (a : Node m → ZMod M → Node m → ℂ) :
    (of fun i j => ∑ b, w b * a i b j).det =
      ∑ f : Node m → ZMod M, (∏ i, w (f i)) * (of fun i j => a i (f i) j).det := by
  let g i b j := w b * a i b j
  have h : (fun i j => ∑ b, w b * a i b j) = fun i => ∑ b, g i b := by
    ext; simp [g]
  rw [h]
  refine (detRowAlternating.toMultilinearMap.map_sum g).trans ?_
  exact Finset.sum_congr rfl fun f _ => det_mul_column _ _

lemma sum_coef [NeZero M] (hz : p 0 = (z : ℂ)) (hx : Good z (vertex p))
    (hr : r ≠ 0) (v : Node m → Node m → ℂ) :
    ∑ c : CycleIndex M m, (data S d R).coef r c *
        (of fun i j =>
          fderiv ℂ ((data S d R).value c i) p (v j) /
          (data S d R).value c i p).det =
      -(fac m)⁻¹ * (-(ω⁻¹) * thetaDer m r z + error S m z) * (of fun i j => v j i).det := by
  rw [Fintype.sum_prod_type, ← sum_variation S hx hr, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ∑ f : Node m → ZMod M, pre σ * (∏ i, weight r (f i)) *
      (of fun i j => dVal S d R p σ i (f i) (v j)).det = _
  simp_rw [mul_assoc (pre σ)]
  rw [← Finset.mul_sum,
    ← det_sum (weight r) (fun i b j => dVal S d R p σ i b (v j))]
  simp_rw [row_formula S d R hz hx hr]
  rw [wheel_det, ← mul_assoc, ← mul_assoc, pre, div_mul_cancel₀ _ (minor_ne σ)]

lemma formula : (data S d R).Formula := by
  intro inst m r s hr hs p hp he v
  let z := ofComplex (p 0)
  have hz : p 0 = (z : ℂ) := by simp [z, ofComplex_apply_of_im_pos hp]
  have hx : Good z (vertex p) := by
    intro i j hij h
    obtain ⟨n,hn⟩ := (lat_iff S.hM).mp h
    exact he i j hij n (((S.e_eq ..).mpr hn).trans (S.P_base d z n).symm)

  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sum_coef S d R hz hx hr, sum_coef S d R hz hx hs,
    hz, eis_eq hr hs z]
  ring

end Wheel

theorem CycleModels.assemblyStep [Analytic.ExtendContinuous] [CurvePackages] : CycleModels := by
  refine ⟨fun M hM => ?_⟩
  obtain ⟨S⟩ := CurvePackages.exists_package M hM
  obtain ⟨d⟩ := S.hasLaw
  obtain ⟨k⟩ := S.kummer d
  let R b := Classical.choice (S.regularize d b)
  exact ⟨⟨S.model d, k, Wheel.data S d R, Wheel.formula S d R⟩⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
