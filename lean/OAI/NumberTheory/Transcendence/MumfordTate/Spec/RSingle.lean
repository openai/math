module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RComparison
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Application of harmonic comparison to a single-ray solution in general coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder Matrix.Norms.Operator
open ODE

variable {n : Type} [Fintype n] [DecidableEq n]

namespace SplitMW

variable {N : Mat n} (J : SplitMW N)

lemma trace_Y : (J.Y * J.Y).trace = 2 * mwDegree N := by
  have e : ((diagW J.w) * (diagW J.w)).trace = 2 * mwDegree N := by
    rw [diagW, diagonal_mul_diagonal, trace_diagonal]
    simp only [←sq]
    exact_mod_cast J.degree.symm
  rw [Y, ←mul_assoc, trace_mul_comm]
  simpa [mul_assoc, cancel J.unit] using e

omit [DecidableEq n] in
lemma tri {s : Mat n} {w : n → ℤ} (hs : s.BlockTriangular w)
    {x : n → ℂ} {a : ℤ} (hx : ∀ i, a < w i → x i = 0) :
    ∀ i, a < w i → (s *ᵥ x) i = 0 := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  change s i j * x j = 0
  rcases lt_or_ge a (w j) with h | h
  · rw [hx _ h, mul_zero]
  · rw [hs (h.trans_lt hi), zero_mul]

lemma rotate {s : Mat n} (hu : IsUnit s) (hs : s.BlockTriangular J.w) :
    ∃ K : SplitMW N, K.Y = J.P * (s⁻¹ * diagW J.w * s) * J.P⁻¹ := by
  let := hu.invertible
  have hcomp {a : ℤ} {x : n → ℂ} :
      x ∈ mw N a ↔ ∀ i, a < J.w i → ((J.P*s⁻¹)⁻¹ *ᵥ x) i = 0 := by
    rw [J.compat, Matrix.mul_inv_rev, unit_inv hu, ←mulVec_mulVec]
    refine ⟨tri hs, fun h => ?_⟩
    have := tri (blockTriangular_inv_of_blockTriangular hs) h
    rwa [mulVec_mulVec, mat_inv_mul hu, one_mulVec] at this
  refine ⟨⟨_, J.unit.mul (mat_inv_unit hu), _, J.sum, hcomp⟩, ?_⟩
  simp [Y, Matrix.mul_inv_rev, unit_inv hu, mul_assoc]

/-- Diagonal scale in splitting. -/
def dilation (p t : ℝ) := J.P * scale J.w p t * J.P⁻¹

end SplitMW

namespace ODE

def dual (g M : Mat n) := g⁻¹ * Mᴴ * g

lemma adj_unit {P : Mat n} (h : IsUnit P) : IsUnit Pᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at *
  simpa

lemma dual_change {P : Mat n} (hu : IsUnit P) (g M : Mat n) :
    dual (Pᴴ * g * P) (P⁻¹ * M * P) = P⁻¹ * dual g M * P := by
  simp [dual, conjTranspose_nonsing_inv, Matrix.mul_inv_rev, mul_assoc, cancel (adj_unit hu)]

def velocity (N : Mat n) (A : ℝ → Mat n) (t : ℝ) : Mat n := (t:ℂ) • ⁅N, A t⁆

def transverse (H A : ℝ → Mat n) (M : Mat n) : Prop :=
  ∀ᶠ t in atTop,
    ⁅A t, M⁆ = ⁅A t, dual (H t) M⁆ ∧
    ⁅A t, ⁅A t, M⁆⁆ = (-2:ℂ) • (M + dual (H t) M)

structure Single (N : Mat n) (H A : ℝ → Mat n) : Prop where
  nil : IsNilpotent N
  tidyH : Tidy H
  tidyA : Tidy A
  pos : ∀ᶠ t in atTop, (H t).PosDef
  det : ∃ c ≠ 0, ∀ᶠ t in atTop, ‖(H t).det‖ = c
  DH : Euler H (fun t => H t * velocity N A t)
  DA : Euler A (fun t => (t:ℂ) • (N + dual (H t) N))
  tr : transverse H A N

lemma Growth.lie {f g : ℝ → Mat n} {x y} {a b : ℝ}
    (hf : Growth a f x) (hg : Growth b g y) :
    Growth (a+b) (fun t => ⁅f t, g t⁆) ⁅x, y⁆ :=
  (hf.mul hg).sub (by rw [add_comm a]; exact hg.mul hf)

namespace Single

variable {N : Mat n} {H A : ℝ → Mat n} (h : Single N H A)
include h

lemma tidyT : Tidy (velocity N A) :=
  Tidy.id.smul (((Tidy.const N).mul h.tidyA).sub (h.tidyA.mul (.const N)))

lemma DT : Euler (velocity N A)
    (fun t => velocity N A t + mon 2 t • ⁅N, dual (H t) N⁆) := by
  let d := fun t : ℝ => (t:ℂ) • (N + dual (H t) N)
  have ha : Euler (fun t => ⁅N, A t⁆) (fun t => ⁅N, d t⁆) := by
    simpa [d, Ring.lie_def] using ((Euler.const N).mul h.DA).sub (h.DA.mul (.const N))
  apply (Euler.id.smul ha).cong
  filter_upwards [eventually_gt_atTop 0] with t ht
  dsimp only [d, velocity]
  rw [lie_smul, lie_add, lie_self, zero_add, smul_smul, add_comm,
    show (2:ℝ)=1+1 by norm_num, mon.add ht, mon.one]

/-- Work in the given standard Jordan basis. -/
def model (J : SplitMW N) (std : J.Standard) : Harmonic n where
  w := J.w
  F := J.nil
  std := std
  H := fun t => J.Pᴴ * H t * J.P
  T := fun t => J.P⁻¹ * velocity N A t * J.P
  tidyH := ((Tidy.const _).mul h.tidyH).mul (.const _)
  tidyT := ((Tidy.const _).mul h.tidyT).mul (.const _)
  pos := h.pos.mono fun _ hp => hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit J.unit)
  det := by
    obtain ⟨c, hc, ht⟩ := h.det
    have hp := norm_ne_zero_iff.mpr J.det.ne_zero
    exact ⟨_, mul_ne_zero (mul_ne_zero hp hc) hp, by
      filter_upwards [ht] with t ht
      simp [ht]⟩
  DH := by
    apply (((Euler.const _).mul h.DH).mul (.const _)).cong
    filter_upwards with t
    simp [mul_assoc, cancel J.unit]
  DT := by
    apply (((Euler.const _).mul h.DT).mul (.const _)).cong
    filter_upwards with t
    have := dual_change J.unit (H t) N
    unfold dual at this
    simp [mul_add, add_mul, SplitMW.nil, this, dual, -conjTranspose_mul,
      transport_lie _ _ (mat_mul_inv J.unit)]

lemma splitting : ∃ J : SplitMW N, Tendsto (velocity N A) atTop (𝓝 J.Y) := by
  obtain ⟨J, std⟩ := exists_standard h.nil
  obtain ⟨s, _, hu, hs, ht⟩ := (h.model J std).left_limit
  obtain ⟨K, hK⟩ := J.rotate hu (fun _ _ => hs _ _)
  refine ⟨K, ?_⟩
  rw [hK]
  simpa [model, Harmonic.Y, mul_assoc, cancel J.unit] using!
    ((Growth.at_zero.mpr ht).left_mul J.P |>.right_mul J.P⁻¹).lim

lemma vec {a : ℤ} {v : n → ℂ} (hv : v ∈ mw N a) :
    ∃ v', Growth a (fun t => H t *ᵥ v) v' := by
  obtain ⟨J, std⟩ := exists_standard h.nil
  obtain ⟨v', hg⟩ := (h.model J std).vec a _ (J.compat.mp hv)
  exact ⟨_, by simpa [model, mulVec_mulVec, mul_assoc, cancel J.unit, cancel (adj_unit J.unit)]
    using (Growth.const J.Pᴴ⁻¹).mulVec hg⟩

lemma criterion (a : ℤ) (v : n → ℂ) :
    v ∈ mw N a ↔ (fun t => star v ⬝ᵥ H t *ᵥ v) =O[atTop] fun t => t ^ (a:ℝ) := by
  obtain ⟨J, std⟩ := exists_standard h.nil
  rw [J.compat]
  simpa only [model, pull_quad, mulVec_mulVec v J.P, mat_mul_inv J.unit, one_mulVec] using
    (h.model J std).criterion a (J.P⁻¹ *ᵥ v)

lemma adjoint (M : Mat n)
    (hm : ∀ a v, v ∈ mw N a → M *ᵥ v ∈ mw N (a-2)) :
    ∃ v, Growth (-2) (fun t => dual (H t) M) v := by
  obtain ⟨J, std⟩ := exists_standard h.nil
  obtain ⟨_, hg⟩ := (h.model J std).adjoint (J.P⁻¹ * M * J.P) (by
    intro i j hij
    change ((J.P⁻¹ * M) *ᵥ J.P.col j) i = 0
    rw [←mulVec_mulVec]
    exact J.compat.mp (hm _ _ (J.col j)) i (by
      change -2 < J.w i - J.w j at hij
      omega))
  refine ⟨_, ((hg.left_mul J.P).right_mul J.P⁻¹).congr ?_⟩
  filter_upwards with t
  change J.P * dual (J.Pᴴ * H t * J.P) _ * _ = _
  rw [dual_change J.unit]
  simp [mul_assoc, cancel J.unit]

lemma A_limit : ∃ x, Growth 0 (fun t => A t - (t:ℂ) • N) x := by
  obtain ⟨_, hg⟩ := h.adjoint N (fun _ _ => mw_lower)
  have he : Euler (fun t => A t - (t:ℂ) • N) (fun t => mon 1 t • dual (H t) N) := by
    simpa [smul_add] using h.DA.sub (Euler.id.smul (.const N))
  simp only [Growth.at_zero]
  exact (h.tidyA.sub (Tidy.id.smul (.const N))).converges he
    ((hg.shift 1).weaken (b := 0) (by norm_num)).lim

/-- The limiting grading gives all transverse directions degree -2. -/
lemma graded {z : Mat n} (hz : Tendsto (velocity N A) atTop (𝓝 z))
    (M : Mat n) (hc : Commute N M) (ht : transverse H A M)
    (hm : ∀ a v, v ∈ mw N a → M *ᵥ v ∈ mw N (a-2)) :
    ⁅z, M⁆ = (-2:ℂ) • M := by
  obtain ⟨_, ha⟩ := h.A_limit
  have ha' : Growth 1 A N := by
    simpa using (ha.weaken zero_lt_one).add (Growth.mono 1 N)
  obtain ⟨_, hd⟩ := h.adjoint M hm
  have hb : Growth 0 (fun t => ⁅A t, M⁆) 0 :=
    ((ha'.lie hd).weaken (by norm_num : (1:ℝ)+ -2 < 0)).congr
      (ht.mono fun _ e => e.1.symm)
  have hr := (((Growth.const M).add
    (hd.weaken (by norm_num : (-2:ℝ)<0))).const_smul (-2)).sub
    (by simpa only [zero_add, lie_zero] using ha.lie hb)
  refine ((Growth.at_zero.mpr hz).right M).unique ?_
  rw [add_zero, sub_zero] at hr
  refine hr.congr ?_
  filter_upwards [ht] with t he
  have e : ⁅N, M⁆ = 0 := sub_eq_zero.mpr hc.eq
  rw [← he.2, sub_lie, sub_sub_cancel, smul_lie, leibniz_lie, e, lie_zero, add_zero, velocity, smul_lie]

lemma log_trace :
    Growth 0 (fun t => (t:ℂ) * -(A t * N).trace) (mwDegree N) := by
  obtain ⟨J, hj⟩ := h.splitting
  have hy := h.graded hj N (Commute.refl _) h.tr (fun _ _ => mw_lower)
  have hl : Tendsto (fun t => (J.Y * velocity N A t).trace / 2) atTop
      (𝓝 ((J.Y * J.Y).trace / 2)) :=
    (((continuous_const.mul continuous_id').matrix_trace.div_const 2).tendsto J.Y).comp hj
  rw [J.trace_Y, mul_div_cancel_left₀ _ (by norm_num)] at hl
  refine Growth.at_zero.mpr (hl.congr fun t => ?_)
  have e : (J.Y * ⁅N, A t⁆).trace = (⁅J.Y, N⁆ * A t).trace := by
    rw [Ring.lie_def, mul_sub, trace_sub, ←mul_assoc, ←mul_assoc, trace_mul_cycle J.Y _ N,
      Ring.lie_def, sub_mul, trace_sub]
  rw [velocity, mul_smul_comm, trace_smul, e, hy, smul_mul_assoc, trace_smul,
    trace_mul_comm, smul_eq_mul, smul_eq_mul]
  ring

lemma determinant {p : ℝ → ℂ} (hp : Tidy p)
    (hn : ∀ᶠ t in atTop, p t ≠ 0)
    (he : Euler p (fun t => ((t:ℂ) * -(A t * N).trace) * p t)) :
    ∃ x ≠ 0, Growth (mwDegree N) p x := by
  obtain ⟨d, x, hx, hg⟩ := hp.lead (by
    intro hz; obtain ⟨_, hn, he⟩ := (hn.and hz).exists; exact hn he)
  have hm := h.log_trace.mul hg
  rw [zero_add] at hm
  have hdx : (d:ℂ) = mwDegree N :=
    mul_right_cancel₀ hx ((hp.euler hg he).unique hm)
  have hd : d = mwDegree N := by exact_mod_cast hdx
  exact ⟨x, hx, hd ▸ hg⟩

/-- Use symmetric normalization in any weight splitting. -/
lemma normalized (K : SplitMW N) :
    ∃ g, Growth 0 (fun t => (K.dilation (-(1/2)) t)ᴴ * H t * K.dilation (-(1/2)) t) g := by
  obtain ⟨J, std⟩ := exists_standard h.nil
  let m := h.model J std
  obtain ⟨_, hc, _, _⟩ := m.center
  have hg := Growth.at_zero.mpr hc
  obtain ⟨_, ha⟩ := scale.change (p := 1/2) (by norm_num) J.w K.w 0 (J.P⁻¹ * K.P)
    (fun i j hij => J.compat.mp (K.col j) i (by omega))
  rw [Int.cast_zero, mul_zero] at ha
  let f t := J.P⁻¹ * K.dilation (-(1/2)) t
  have hb : ∃ y, Growth 0 (fun t => scale m.w (1/2) t * f t) y :=
    ⟨_, by simpa [m, model, f, SplitMW.dilation, mul_assoc] using ha.right_mul K.P⁻¹⟩
  obtain ⟨_, hb⟩ := hb
  have e := (hb.adj.mul hg).mul hb
  rw [zero_add, zero_add] at e
  refine ⟨_, e.congr ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [conjTranspose_mul, scale.adj, ←mul_assoc, mul_assoc (f t)ᴴ, mul_assoc (f t)ᴴ, m.recover ht]
  simp [f, m, model, mul_assoc, conjTranspose_nonsing_inv, cancel J.unit, cancel (adj_unit J.unit)]

end Single
end ODE

namespace SplitMW

variable {N : Mat n} (J : SplitMW N)

lemma inv_dilation {t : ℝ} (ht : 0 < t) (p : ℝ) :
    (J.dilation p t)⁻¹ = J.dilation (-p) t := by
  simp [dilation, Matrix.mul_inv_rev, scale.neg _ ht, unit_inv J.unit, mul_assoc]

lemma dilation_eq {t : ℝ} (ht : 0 < t) (p : ℝ) :
    J.dilation p t = NormedSpace.exp (((Real.log t * p : ℝ):ℂ) • J.Y) := by
  rw [Y, ←smul_mul_assoc, ←mul_smul_comm, Matrix.exp_conj _ _ J.unit, diagW,
    ←diagonal_smul, Matrix.exp_diagonal, dilation, scale]
  congr 3
  funext i
  simp [mon, Real.rpow_def_of_pos ht, mul_assoc, Complex.exp_eq_exp_ℂ]

lemma dilation_contract {t : ℝ} (ht : 0 < t) (M : Mat n)
    (hm : ⁅J.Y, M⁆ = (-2:ℂ) • M) :
    J.dilation (1/2) t * M * (J.dilation (1/2) t)⁻¹ = (t:ℂ)⁻¹ • M := by
  let L := J.P⁻¹ * M * J.P
  have hl : ⁅diagW J.w, L⁆ = (-2:ℂ) • L := by
    have := transport_lie _ _ (mat_mul_inv J.unit) J.Y M
    rw [hm] at this
    simpa [Y, L, mul_assoc, cancel J.unit] using this.symm
  have he := scale.shift J.w ht (1/2) (-2) L (by
    intro i j hij
    have h := congrArg (fun x : Mat n => x i j) hl
    simp only [lie_diagW, Matrix.smul_apply, smul_eq_mul] at h
    by_contra hn
    exact hij (by exact_mod_cast mul_right_cancel₀ hn h))
  rw [show (1/2:ℝ)*((-2:ℤ):ℝ) = -1 by norm_num, mon.neg ht, mon.one] at he
  rw [J.inv_dilation ht]
  simpa [dilation, L, mul_assoc, cancel J.unit] using congrArg (fun x => J.P * x * J.P⁻¹) he

end SplitMW
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
