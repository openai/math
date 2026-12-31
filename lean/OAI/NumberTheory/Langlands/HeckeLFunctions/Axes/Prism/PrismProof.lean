module

import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Sharp
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism
import OAI.NumberTheory.Langlands.RatPSD.Lift
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.ProbeProof

/-!
# Building anchors from prism data

For any subset price (the sum of its leg prices) we have markings of
the legs in height spaces. Taking adjoints produces the maps from legs
to the price Hilbert space; by unary approximation, those adjoints
are isometries on the selected legs and themselves approximated by
any unary lifts. The approximation also proves compatibility with
actor extensions and subset restrictions. Finally we apply the probe
criterion to the full price.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism

open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

variable {X} [Points k] (P : X.Prism) (a : X.Actor) (s : Finset (Fin n))

def v : Phi a.R →+ K.V n where
  toFun p := WithLp.toLp 2 (fun i => if i ∈ s then P.mark a i p else 0)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [ite_add_ite]

def project : (P.part a s).q.H →L[ℝ] K.V n :=
  (P.part a s).q.lift (P.v a s)

def j : K.V n →L[ℝ] (P.part a s).q.H :=
  (P.project a s).adjoint

lemma v_apply (p i) : P.v a s p i = if i ∈ s then P.mark a i p else 0 := rfl

variable [Points.HeightAPI k]

lemma part_q (p) : (P.part a s).q p = ∑ i ∈ s, (P.fee a i).q p := by
  obtain ⟨_,h⟩ := Phi.exists_lift a.good.isFlatRing p
  rw [Trop.Price.q_lift _ a.good h, part, Trop.Price.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Trop.Price.q_lift _ a.good h).symm

namespace Good

variable {P} {a : X.Actor} {m : Metering K} (h : P.Good m)
include h
variable (b : X.Actor) (t : Finset (Fin n))

lemma bound (p) : ‖P.v b t p‖ ≤ 1 * (P.part b t).q.norm p := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (RatPSD.norm_nonneg ..),
    PiLp.norm_sq_eq_of_L2, RatPSD.norm_sq, part_q]
  simp only [v_apply, apply_ite (‖·‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_le_sum fun _ _ => h.le ..

lemma project_of (p) :
    P.project b t ((P.part b t).q.of p) = P.v b t p :=
  RatPSD.lift_of _ (h.bound b t) p

lemma norm_project : ‖P.project b t‖ ≤ 1 :=
  RatPSD.norm_lift_le _ zero_le_one (h.bound b t)

lemma norm_j_le (z) : ‖P.j b t z‖ ≤ ‖z‖ := by
  have : ‖P.j b t‖ ≤ 1 := by
    rw [j, LinearIsometryEquiv.norm_map]; exact h.norm_project b t
  simpa using (P.j b t).le_of_opNorm_le this z

set_option backward.isDefEq.respectTransparency.types false in
/-- Gap identity, initially with defect term. -/
lemma identity (p) (z : K.V n) :
    dist ((P.part b t).q.of p) (P.j b t z) ^ 2 =
      ‖P.j b t z‖ ^ 2 - (∑ i ∈ t, ‖z i‖ ^ 2) + ∑ i ∈ t, P.gap b i p (z i) := by
  rw [dist_eq_norm, norm_sub_sq_real, RatPSD.norm_of, RatPSD.norm_sq, part_q,
    j, ContinuousLinearMap.adjoint_inner_right, h.project_of, PiLp.inner_apply]
  have r (i) : ⟪P.v b t p i,z i⟫ = if i ∈ t then ⟪P.mark b i p,z i⟫ else 0 := by
    rw [v_apply]; split <;> simp
  simp only [r,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma j_zero {i} (hi : i ∉ t) (x : K.H) : P.j b t (Legs.single ℝ i x) = 0 := by
  refine ext_inner_left ℝ fun y => ?_
  induction y using (P.part b t).q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    rw [inner_zero_right, j, ContinuousLinearMap.adjoint_inner_right, h.project_of,
      PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · simp [hk, v_apply, hi]
    · simp [Legs.single_apply, hk]

variable {b}

omit [Points.HeightAPI k] in
lemma gap_single {i f} (hf : X.Tracks b.act i f) (p) (x : K.H) :
    (∑ k ∈ t, P.gap b k (Phi.map f p) (Legs.single ℝ i x k)) =
      if i ∈ t then dist ((m.marking _).put p) ((m.marking _).embed x) ^ 2 else 0 := by
  simp only [Legs.single_apply]
  rw [← Finset.sum_ite_eq' t i (fun k => dist ((m.marking _).put p) ((m.marking _).embed x) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · subst k; exact h.here hf ..
  · rename_i hk
    simp [gap, h.there hf _ hk]

variable (b)

lemma sat {i} (hi : i ∈ t) (x : K.H) :
    ‖P.j b t (Legs.single ℝ i x)‖ ^ 2 = ‖x‖ ^ 2 := by
  refine le_antisymm (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr ?_) ?_
  · simpa using h.norm_j_le b t (Legs.single ℝ i x)
  obtain ⟨f,hf⟩ := b.tracks i
  obtain ⟨p,hp⟩ := h.approx x
  rw [tendsto_iff_dist_tendsto_zero] at hp
  rw [← sub_nonpos]
  have ht := hp.pow 2
  rw [zero_pow (by decide)] at ht
  refine ge_of_tendsto' ht fun r => ?_
  have e := h.identity b t (Phi.map f (p r)) (Legs.single ℝ i x)
  rw [h.gap_single t hf, ite_eq_left hi] at e
  have l := (sq_nonneg _).trans_eq e
  simp [Legs.single_apply, apply_ite (‖·‖), ite_pow, hi] at l
  linarith

lemma pj_single (i) (x : K.H) :
    P.project b t (P.j b t (Legs.single ℝ i x)) =
      if i ∈ t then Legs.single ℝ i x else 0 := by
  split
  next hi =>
    let z := Legs.single ℝ i x
    let y := P.project b t (P.j b t z)
    have l : ‖y‖ ≤ ‖z‖ := by
      refine le_trans ?_ (h.norm_j_le b t z)
      simpa using (P.project b t).le_of_opNorm_le (h.norm_project b t) (P.j b t z)
    have e : ⟪y,z⟫ = ‖z‖ ^ 2 := by
      change ⟪P.project b t _,_⟫ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← j, real_inner_self_eq_norm_sq]
      simpa [z] using h.sat b t hi x
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    change dist y z ^ 2 = 0
    refine le_antisymm ?_ (sq_nonneg _)
    rw [dist_eq_norm, norm_sub_sq_real, e]
    linarith [pow_le_pow_left₀ (norm_nonneg _) l 2]
  next hi => rw [h.j_zero b t hi, map_zero]

lemma norm_j (z) : ‖P.j b t z‖ ^ 2 = ∑ i ∈ t, ‖z i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [j]
  rw [ContinuousLinearMap.adjoint_inner_right]
  nth_rw 1 [← Legs.sum_single ℝ z]
  rw [map_sum, map_sum, sum_inner]
  simp only [h.pj_single]
  have r (i) : ⟪if i ∈ t then Legs.single ℝ i (z i) else 0,z⟫ =
      if i ∈ t then ‖z i‖ ^ 2 else 0 := by
    split
    · rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [Legs.single_apply]
      · intro k _ hk; simp [Legs.single_apply, hk]
      · simp
    · rw [inner_zero_left]
  simp [r]

lemma dist_j (p z) :
    dist ((P.part b t).q.of p) (P.j b t z) ^ 2 = ∑ i ∈ t, P.gap b i p (z i) := by
  rw [h.identity, h.norm_j, sub_self, zero_add]

variable {b}

lemma dist_single {i f} (hf : X.Tracks b.act i f) (p) (x : K.H) :
    dist ((P.part b t).q.of (Phi.map f p)) (P.j b t (Legs.single ℝ i x)) =
      if i ∈ t then dist ((m.marking _).put p) ((m.marking _).embed x) else 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (by split <;> positivity), h.dist_j,
    h.gap_single t hf, ite_pow]
  simp

lemma tendsto {i f} (hf : X.Tracks b.act i f)
    {p : ℕ → _} {x : K.H}
    (hp : Tendsto (fun n => (m.marking _).put (p n)) atTop (𝓝 ((m.marking _).embed x))) :
    Tendsto (fun n => (P.part b t).q.of (Phi.map f (p n))) atTop
      (𝓝 (P.j b t (Legs.single ℝ i x))) := by
  rw [tendsto_iff_dist_tendsto_zero] at hp ⊢
  simp only [h.dist_single t hf]
  split
  · exact hp
  · exact tendsto_const_nhds

variable (e : a.Over b)

omit [Points.HeightAPI k] in
lemma pull : ((P.part b t).comap e.f.hom) = P.part a t := by
  ext
  simp only [part, Trop.Price.comap_apply, Trop.Price.sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (h.comp e i) _

lemma map_le (p) :
    (P.part b t).q.norm (Phi.map e.f p) ≤ 1 * (P.part a Finset.univ).q.norm p := by
  rw [one_mul, ← sq_le_sq₀ (RatPSD.norm_nonneg ..) (RatPSD.norm_nonneg ..),
    RatPSD.norm_sq, RatPSD.norm_sq, ← Trop.Price.q_comap _ a.good b.good e.f,
    h.pull, part_q, part_q]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => RatPSD.nonneg ..)

open Jet

def test : Test (P.part a Finset.univ) where
  S := b.R
  good := b.good
  b := P.part b t
  inc := e.f
  cost {D} hD := by
    rw [← Trop.Price.comap_apply, h.pull, part, part,
      Trop.Price.sum_apply, Trop.Price.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Trop.Price.nonneg _ hD)
  f := RatPSD.map _ _ (Phi.map e.f)
  contract := RatPSD.norm_map_le _ _ zero_le_one (h.map_le t e)
  f_of := RatPSD.map_of _ _ (h.map_le t e)

lemma f_j (z) : (h.test t e).f (P.j a Finset.univ z) = P.j b t z := by
  rw [← Legs.sum_single ℝ z, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p,hp⟩ := h.approx (z i)
  obtain ⟨f,hf⟩ := a.tracks i
  apply tendsto_nhds_unique _ (h.tendsto t (e.track hf) hp)
  refine (((h.test t e).f.continuous.tendsto _).comp
    (h.tendsto Finset.univ hf hp)).congr (fun n => ?_)
  rw [Function.comp_apply, Test.f_of, Phi.map_comp]
  rfl

variable (a)

lemma probes (mix : P.Mix) :
    Probes K.H.quat (P.part a Finset.univ) (P.j a Finset.univ) where
  single i := by
    refine ⟨h.test {i} a.refl, fun z => ?_⟩
    erw [h.f_j, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖P.j a _ z‖ ^ 2 = _
    rw [h.norm_j,Finset.sum_singleton]
  mixed p _ z B hB c u v hu hv ε he := by
    obtain ⟨b,x,⟨e⟩,hx,hD⟩ := mix a p z B hB c u v hu hv ε he
    refine ⟨h.test {p.i,p.j} e,x,fun σ r => ?_,hD⟩
    erw [h.f_j, ← dist_eq_norm, ← sq_le_sq₀ dist_nonneg he.le]
    change dist ((P.part b _).q.of _) _ ^ 2 ≤ _
    rw [h.dist_j]
    exact hx σ r

lemma bundle (mix : P.Mix) :
    ∃ j : K.V n →ₗᵢ[ℝ] a.price.q.H,
      DetectsPair K.H.quat a.price j.toContinuousLinearMap ∧
      Detects K.H.quat a.price j.toContinuousLinearMap ∧
      ∀ {i f}, X.Tracks a.act i f → ∀ x v,
        dist (a.price.q.of (Phi.map f x)) (j (Legs.single ℝ i v)) =
          dist ((m.marking _).put x) ((m.marking _).embed v) := by
  rw [← h.total]
  let j : K.V n →ₗᵢ[ℝ] (P.part a Finset.univ).q.H := {
    P.j a Finset.univ with
    norm_map' z := by
      change ‖P.j a _ z‖ = ‖z‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_j,
        PiLp.norm_sq_eq_of_L2] }
  refine ⟨j,(h.probes a mix).detectsPair,(h.probes a mix).detects,fun hf x v => ?_⟩
  simpa only [Finset.mem_univ, ite_true] using! h.dist_single Finset.univ hf x v

/-- Detection from the prism criterion. -/
public theorem sharp (mix : P.Mix) : X.Sharp m := by
  intro R ρ hr hg ht
  obtain ⟨j,p,d,e⟩ := h.bundle ⟨R,ρ,hr,hg,ht⟩ mix
  exact ⟨⟨j,d,e⟩,p⟩

end Good

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism
