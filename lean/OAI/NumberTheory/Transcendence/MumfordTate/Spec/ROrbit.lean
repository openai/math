module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RSingle
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDerivative
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJoint
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RMask
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MPoly

/-!
# Ray estimates for nilpotent orbits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator ComplexOrder
open ODE

variable {r n : Type} [Fintype r] [DecidableEq n] [Fintype n]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

lemma real_smul (t : ℝ) (x : E) : t • x = (t:ℂ) • x :=
  (algebraMap_smul ℂ t x).symm

lemma ODE.Tidy.poly {f : ℝ → E} (hf : IsPoly ℝ f) : Tidy f := by
  refine hf.induction_on Tidy.const (fun _ _ => Tidy.add) ?_
  intro L g hg
  refine ((Tidy.id.mul (.const (L 1:ℂ))).smul hg).congr (.of_forall fun t => ?_)
  dsimp only
  rw [real_smul, ←Complex.ofReal_mul, ←smul_eq_mul (a := t), ←map_smul, smul_eq_mul, mul_one]

lemma Euler_shift {f f' : ℝ → E}
    (h : ∀ᶠ t in atTop, HasDerivAt (fun s => f (t+s)) (f' t) 0) :
    Euler f (fun t => (t:ℂ) • f' t) := by
  filter_upwards [h] with t ht
  rw [←real_smul]
  have hd : HasDerivAt (fun s => t*s-t) t 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).const_mul t).sub_const t
  rw [show (0:ℝ) = t*1-t by ring] at ht
  simpa [Function.comp_def] using ht.scomp 1 hd

end

namespace Pairing

variable {B : Pairing n} {M N : Mat n}

lemma Skew.eq (hm : B.Skew M) : Mᴴ * B.Q = -(B.Q*M) :=
  eq_neg_of_add_eq_zero_left hm

lemma Skew.real (hm : B.Skew M) (t : ℝ) : B.Skew ((t:ℂ) • M) := by
  simp [Skew, hm.eq]

lemma Skew.lie (hm : B.Skew M) (hn : B.Skew N) : B.Skew ⁅M, N⁆ := by
  rw [Skew, adj_lie, Ring.lie_def, Ring.lie_def, sub_mul, mul_assoc, mul_assoc Mᴴ, hm.eq, hn.eq,
    mul_neg, mul_neg, ←mul_assoc, ←mul_assoc Mᴴ, hm.eq, hn.eq]
  simp only [neg_mul, mul_assoc, mul_sub]
  abel

lemma Skew.limit {f : ℝ → Mat n} (hf : Tendsto f atTop (𝓝 M))
    (hs : ∀ᶠ t in atTop, B.Skew (f t)) : B.Skew M :=
  tendsto_nhds_unique
    (((lim_adj hf).mul_const B.Q).add (hf.const_mul B.Q))
    (tendsto_const_nhds.congr' (hs.mono fun _ h => h.symm))

namespace Positive

variable {F : Filtration n} (hf : B.Positive F)
include hf

lemma lie_A_C : ⁅B.A F, B.C F⁆ = 0 := by
  apply hf.ext_gr_right
  intro p _
  rw [Ring.lie_def]
  simp [sub_mul, mul_assoc, hf.A_mul_gr, hf.C_mul_gr, smul_smul, mul_comm]

lemma dual_skew (hs : B.Skew M) :
    dual (B.H F) M = -(B.C F * M * B.C F) := by
  apply hf.posDef.isUnit.mul_left_cancel
  rw [dual, ←mul_assoc, ←mul_assoc, mat_mul_inv hf.posDef.isUnit, one_mul, H, ←mul_assoc, hs.eq,
    mul_neg, ←mul_assoc, ←mul_assoc, mul_assoc _ (B.C F) (B.C F), hf.C_sq, mul_one, neg_mul]

lemma transverse_id (hl : Lowers M F) (hs : B.Skew M) :
    ⁅B.A F, M⁆ = ⁅B.A F, dual (B.H F) M⁆ ∧
    ⁅B.A F, ⁅B.A F, M⁆⁆ = (-2:ℂ) • (M + dual (B.H F) M) := by
  refine ⟨?_, hf.ad_adj hl hs⟩
  rw [hf.dual_skew hs, lie_neg, lie_mul, lie_mul, hf.lie_A_C, mul_zero, zero_mul, add_zero,
    zero_add, mul_assoc, hf.lie_C_anticomm hl hs, mul_neg, neg_neg, ←mul_assoc, hf.C_sq, one_mul]

end Positive
end Pairing

namespace Orbit

variable {B : Pairing n} {N : r → Mat n} {f : Fr n} {c : ℝ}
    (h : Orbit B N f c) {u v : r → ℝ}

def ray (_ : Orbit B N f c) (u : r → ℝ) (t : ℝ) := f.atY N (t • u)
def H (u : r → ℝ) (t : ℝ) := B.H (h.ray u t).fil
def A (u : r → ℝ) (t : ℝ) := B.A (h.ray u t).fil
def D (u : r → ℝ) (t : ℝ) := (h.ray u t).den B

lemma poly (u : r → ℝ) : Fr.Poly (h.ray u) :=
  (Fr.Poly.const f).atY h.toLogs (IsPoly.id.smul IsPoly.const)

lemma tidyD (u) : Tidy (h.D u) :=
  .poly ((h.poly u).den B)

lemma val (u t) : (h.ray u t).Valid := h.valid.atY ..

include h in
lemma skew_lin (u) : B.Skew (lin N u) := h.toLogs.skew_pencil u

include h in
lemma nil_lin (u) : IsNilpotent (lin N u) := h.toLogs.nil_pencil _

lemma low (u t i) : Lowers (N i) (h.ray u t).fil := h.lowers_atY i _

lemma low_lin (u t v) : Lowers (lin N v) (h.ray u t).fil := by
  intro p x hx
  simp only [lin, pencil, sum_mulVec, smul_mulVec]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.low u t i p x hx)

lemma shift (u : r → ℝ) (t s : ℝ) :
    h.ray u (t+s) = (h.ray u t).act (flow (lin N u) s) := by
  rw [ray, add_smul, ←h.toLogs.atY_atY, Fr.atY, Spec.shift, pencil_imVec, lin_smul,
    smul_comm Complex.I, ← real_smul]
  rfl

lemma shift_fil (u t s) :
    (h.ray u (t+s)).fil = push (flow (lin N u) s) (h.ray u t).fil := by
  rw [h.shift, Fr.fil_act]

section

variable (hu : ∀ i, 0 < u i)
include hu

lemma positive : ∀ᶠ t in atTop, B.Positive (h.ray u t).fil := by
  have he : ∀ᶠ t in atTop, ∀ i, c < t * u i :=
    eventually_all.mpr fun i => (eventually_gt_atTop _).mono fun _ => (div_lt_iff₀ (hu i)).mp
  exact he.mono fun _ ht => h.pos _ ht

lemma local_positive :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 0, B.Positive (push (flow (lin N u) s) (h.ray u t).fil) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.positive hu)
  filter_upwards [eventually_gt_atTop a] with t ht
  filter_upwards [lt_mem_nhds (sub_neg.mpr ht)] with s hs
  rw [←h.shift_fil]
  exact ha _ ((sub_lt_iff_lt_add'.mp hs).le)

lemma nonzero : ∀ᶠ t in atTop, h.D u t ≠ 0 :=
  (h.positive hu).mono fun t => (h.val u t).den_ne_zero

lemma transverse_lin (v : r → ℝ) : transverse (h.H u) (h.A u) (lin N v) :=
  (h.positive hu).mono fun t hp => hp.transverse_id (h.low_lin u t v) (h.skew_lin v)

lemma single : Single (lin N u) (h.H u) (h.A u) where
  nil := h.nil_lin u
  tidyH := by
    refine ((h.tidyD u).inv.smul (.poly ((h.poly u).hNum B))).congr ?_
    filter_upwards [h.positive hu, h.nonzero hu] with t hp hn
    rw [(h.val u t).hNum_eq hp]
    exact inv_smul_smul₀ hn _
  tidyA := by
    refine ((h.tidyD u).inv.smul (.poly ((h.poly u).aNum B))).congr ?_
    filter_upwards [h.positive hu, h.nonzero hu] with t hp hn
    rw [(h.val u t).aNum_eq hp]
    exact inv_smul_smul₀ hn _
  pos := (h.positive hu).mono fun _ hp => hp.posDef
  det := ⟨‖B.Q.det‖, norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero,
    (h.positive hu).mono fun _ hp => hp.H_det⟩
  DH := by
    simp only [velocity, mul_smul_comm]
    apply Euler_shift
    filter_upwards [h.positive hu, h.local_positive hu] with t hp hl
    simp only [H, h.shift_fil]
    exact hp.d_H (h.low_lin u t u) (h.skew_lin u) hl
  DA := by
    apply Euler_shift
    filter_upwards [h.positive hu, h.local_positive hu] with t hp hl
    simp only [A, h.shift_fil]
    exact hp.d_A (h.low_lin u t u) (h.skew_lin u) hl
  tr := h.transverse_lin hu u

lemma determinant : ∃ x ≠ 0, Growth (mwDegree (lin N u)) (h.D u) x := by
  apply (h.single hu).determinant (h.tidyD u) (h.nonzero hu)
  simp_rw [mul_assoc, ←smul_eq_mul (a:=((_ : ℝ) : ℂ))]
  apply Euler_shift
  filter_upwards [h.positive hu] with t hp
  simp only [D, h.shift]
  rw [mul_comm]
  exact (h.val u t).d_den hp (h.skew_lin u) (h.nil_lin u)

end

variable [DecidableEq r]
variable (hc : RayControl)
include h hc

lemma mw_le (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    mw (lin N u) ≤ mw (lin N v) := by
  intro a x hx
  rw [(h.single hv).criterion]
  refine Asymptotics.IsBigO.trans ?_ (((h.single hu).criterion a x).mp hx)
  have := hc B N f.fil h.toLogs h.lowers ⟨c, fun y hy => by simpa [Fr.fil_atY] using! h.pos y hy⟩
    v u hv hu x
  simpa only [H, ray, Fr.fil_atY] using! this

lemma mw_eq (hu : ∀ i, 0 < u i) :
    mw (lin N u) = mw (∑ i, N i) := by
  rw [←lin_one]
  exact (h.mw_le hc hu (fun _ => zero_lt_one)).antisymm
    (h.mw_le hc (fun _ => zero_lt_one) hu)

lemma det_limit (hu : ∀ i, 0 < u i) :
    ∃ x ≠ 0, Growth (mwDegree (∑ i, N i)) (h.D u) x := by
  obtain ⟨J, _⟩ := exists_standard (h.nil_lin u)
  rw [←J.degree_eq (h.mw_eq hc hu)]
  exact h.determinant hu

lemma splitting : ∃ J : SplitMW (∑ i, N i), B.Skew J.Y ∧
    ∀ i, ⁅J.Y, N i⁆ = (-2:ℂ) • N i := by
  rw [←lin_one]
  have hu (i) : 0 < (1:r → ℝ) i := zero_lt_one
  obtain ⟨J, hz⟩ := (h.single hu).splitting
  refine ⟨J, .limit hz ((h.positive hu).mono fun t hp => ((h.skew_lin _).lie hp.A_skew).real t),
    fun i => (h.single hu).graded hz _ (commute_pencil_right N _ (h.comm i)).symm
      ((h.positive hu).mono fun t hp => hp.transverse_id (h.low _ t i) (h.skew i)) ?_⟩
  intro a x hx
  let v : r → ℝ := 1 + Pi.single i 1
  have hv (j) : 0 < v j := by simp [v, Pi.single_apply]; split <;> norm_num
  have e : mw (lin N v) = mw (lin N 1) := by rw [h.mw_eq hc hv, lin_one]
  have := mw_lower (e.symm ▸ hx : x ∈ mw (lin N v) a)
  rw [e, lin_add, add_mulVec] at this
  simpa [lin, pencil, Pi.single_apply] using sub_mem this (mw_lower hx)

lemma face_splitting (s : Finset r) :
    ∃ J : SplitMW (∑ i ∈ s, N i), ∀ i ∈ s, ⁅J.Y, N i⁆ = (-2:ℂ) • N i := by
  obtain ⟨J, _, hJ⟩ := (h.mask s (y := fun _ => c+1) (fun _ _ => lt_add_one c)).splitting hc
  rw [←sum_mask]
  exact ⟨J, fun i hi => by simpa [Spec.mask, hi] using hJ i⟩

open Groups in
lemma joint (hN : ∀ i, IsRationalPoint ℚ (N i))
    {ι : Type} [LinearOrder ι] [Fintype ι] (s : ι → Finset r) (hs : Antitone s) :
    ∃ (S : Mat n) (w : ι → n → ℤ),
      IsUnit S ∧ IsRationalPoint ℚ S ∧
      ∀ j, FitsMW (∑ i ∈ s j, N i) S (w j) := by
  apply joint_basis
  · intro j
    exact Finset.sum_induction _ _ (fun _ _ => IsRationalPoint.add) isRationalPoint_zero
      (fun i _ => hN i)
  · intro j
    obtain ⟨J, hJ⟩ := h.face_splitting hc (s j)
    refine ⟨J, fun k hk => ?_⟩
    rw [Finset.mul_sum, Finset.sum_mul, ←Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => hJ i (hs hk.le hi)

lemma normalized (hu : ∀ i, 0 < u i) (J : SplitMW (∑ i, N i)) :
    ∃ g, Growth 0 (fun t => (J.dilation (-(1/2)) t)ᴴ * h.H u t * J.dilation (-(1/2)) t) g :=
  (h.single hu).normalized (J.rebase (h.mw_eq hc hu).symm)

lemma bounds_of_limit (hl : ∃ (g : Fr n) (k : ℂ), Orbit B N g 0 ∧ k ≠ 0 ∧
    ∀ u : r → ℝ, (∀ i, 0 < u i) →
      Growth (mwDegree (∑ i, N i)) (h.D u) (k * (g.atY N u).den B)) :
    RayBounds B N f where
  den u hu := by
    obtain ⟨_, _, hd⟩ := h.det_limit hc hu
    simpa using! hd.bigO
  joint := h.joint hc
  limit := by
    obtain ⟨g, k, hg, hk, hg'⟩ := hl
    refine ⟨g, k, hg, hk, fun u hu => (hg' u hu).tendsto.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [mon.neg ht]
    simp [mon, div_eq_inv_mul, D, ray]
  a u hu := by
    obtain ⟨_, _, hd⟩ := h.det_limit hc hu
    obtain ⟨_, ha⟩ := (h.single hu).A_limit
    have := (hd.smul ha).bigO
    simp only [add_zero, Real.rpow_natCast] at this
    refine this.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [h.positive hu] with t hp
    change _ = (h.ray u t).aNum B - h.D u t • _
    rw [lin_smul, (h.val u t).aNum_eq hp, smul_sub]
    rfl
  h u hu w v hv := by
    obtain ⟨_, _, hd⟩ := h.det_limit hc hu
    rw [←h.mw_eq hc hu] at hv
    obtain ⟨_, hh⟩ := (h.single hu).vec hv
    have := (hd.smul hh).bigO
    rw [←Int.cast_natCast, ←Int.cast_add] at this
    simp only [Real.rpow_intCast] at this
    refine this.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [h.positive hu] with t hp
    change _ = (h.ray u t).hNum B *ᵥ v
    rw [(h.val u t).hNum_eq hp, smul_mulVec]
    rfl

end Orbit
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
