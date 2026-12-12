module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowCone

import OAI.NumberTheory.Transcendence.Geo.An.Hadamard
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import Mathlib.Analysis.Complex.AbsMax

/-!
# Sections on smooth cones

Homogeneous holomorphic functions on the cone (i.e. twisted sections).
Degree zero is finite-dimensional by the maximum principle. Restriction
to a good linear slice gives the usual exact sequence (except at the
left if the slice contains components).
-/

@[expose] public section
noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic

section

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {f g : X → ℂ} {x : X}

/-- Divide near a submersive zero. -/
theorem HasDim.divide {m} (hd : HasDim x m) (hf : HolAt f x)
    (hg : HolAt g x) (hs : Surjective (dHol g x)) (hgx : g x = 0)
    (hv : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ q : X → ℂ, HolAt q x ∧ ∀ᶠ y in 𝓝 x, g y * q y = f y := by
  obtain ⟨e, hx, -, eg⟩ := hd.exists_split_chart (hasDim_cdim _) hg hs
  let F := f ∘ e.symm
  have hF : AnalyticAt ℂ F (e x) :=
    ((show HolAt f (e.symm (e x)) from (e.left_inv hx).symm ▸ hf).comp
      (e.symm.regAt (e.map_source hx))).analyticAt
  let b := fun y ↦ ((0 : ℂ), (e y).2)
  have hb : HolAt b x := regAt_const.prodMk (regAt_snd.comp (e.regAt hx))
  have bx : b x = e x := Prod.ext ((eg x).trans hgx).symm rfl
  let p := fun y ↦ (e y, b y)
  have hp : HolAt p x := (e.regAt hx).prodMk hb
  have px : p x = (e x, e x) := Prod.ext rfl bx
  have hQ : AnalyticAt ℂ (fun z ↦ divDiff F z.1 z.2 (1, 0)) (p x) := by
    rw [px]
    exact ((ContinuousLinearMap.apply ℂ ℂ (1, 0)).analyticAt _).fun_comp (divDiff_analyticAt hF)
  refine ⟨_, (holAt_iff.mpr hQ).comp hp, ?_⟩
  have tb := hb.continuousAt.tendsto
  rw [bx] at tb
  have tp := hp.continuousAt.tendsto
  rw [px] at tp
  have ts := (e.symm.continuousAt (e.map_source hx)).tendsto.comp tb
  rw [e.left_inv hx] at ts
  filter_upwards [ts.eventually hv, tb.eventually (e.open_target.eventually_mem (e.map_source hx)),
    e.open_source.eventually_mem hx, tp.eventually (divDiff_eventually hF)]
    with y hy ht hu he
  have heq : g (e.symm (b y)) = 0 := by rw [← eg, e.right_inv ht]
  change g y * divDiff F _ _ (1, 0) = _
  rw [← smul_eq_mul, ← map_smul]
  rw [show g y • ((1, 0)) = (p y).1 - (p y).2 from by ext <;> simp [p, b, eg]]
  rw [he]
  change f (e.symm (e y)) - f (e.symm (b y)) = _
  rw [show f (e.symm (b y)) = 0 from hy heq, e.left_inv hu, sub_zero]

omit [Plots X] in
private theorem cancel_dense {a b : X → ℂ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (e : ∀ᶠ y in 𝓝 x, g y * a y = g y * b y)
    (h : ¬ (∀ᶠ y in 𝓝 x, g y = 0)) :
    a x = b x := by
  by_contra hn
  apply h
  filter_upwards [e, (ha.sub hb).eventually_ne (sub_ne_zero.mpr hn)] with y hy hne
  by_contra hz
  exact hne (sub_eq_zero.mpr (mul_left_cancel₀ hz hy))

private theorem divide_global [CManifold X] (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x)
    (hs : ∀ x, g x = 0 → Surjective (dHol g x) ∨ ∀ᶠ y in 𝓝 x, g y = 0)
    (hv : ∀ x, g x = 0 → f x = 0) :
    ∃ q : X → ℂ, (∀ x, HolAt q x) ∧ (∀ x, g x * q x = f x) ∧
      ∀ x, (∀ᶠ y in 𝓝 x, g y = 0) → q x = 0 := by
  have local_exists (x : X) : ∃ q : X → ℂ, HolAt q x ∧
      (∀ᶠ y in 𝓝 x, g y * q y = f y) ∧ ((∀ᶠ y in 𝓝 x, g y = 0) → q x = 0) := by
    by_cases h : ∀ᶠ y in 𝓝 x, g y = 0
    · exact ⟨_, regAt_const, h.mono (fun y hy ↦ by rw [hv y hy, mul_zero]), fun _ ↦ rfl⟩
    by_cases hx : g x = 0
    · obtain ⟨q, hq, e⟩ := (hasDim_cdim _).divide (hf _) (hg _) ((hs x hx).resolve_right h)
        hx (.of_forall hv)
      exact ⟨q, hq, e, fun hh ↦ (h hh).elim⟩
    refine ⟨_, ((hg x).inv hx).mul (hf x),
      ((hg x).continuousAt.eventually_ne hx).mono (fun _ hy ↦ mul_inv_cancel_left₀ hy _),
      fun hh ↦ (h hh).elim⟩
  choose q hq e hz using local_exists
  refine ⟨fun x ↦ q x x, fun x ↦ ?_, fun x ↦ (e x).self_of_nhds, hz⟩
  by_cases h : ∀ᶠ y in 𝓝 x, g y = 0
  · exact regAt_const.congr (h.eventually_nhds.mono fun y hy ↦ (hz y hy).symm)
  have hh : ∀ᶠ y in 𝓝 x, ¬ ∀ᶠ z in 𝓝 y, g z = 0 :=
    not_frequently.mp fun hf ↦ h ((hasDim_cdim x).eventuallyEq (hg x) regAt_const hf)
  apply (hq x).congr
  filter_upwards [(hq x).eventually, (e x).eventually_nhds, hh] with y hy ey h
  exact cancel_dense hy.continuousAt (hq y).continuousAt
    ((ey.and (e y)).mono fun _ he ↦ he.1.trans he.2.symm) h

end

namespace Chow

variable {ι : Type} [Fintype ι]
variable {S T : Set (ι → ℂ)} {L : (ι → ℂ) →L[ℂ] ℂ}
variable {d : ℕ}

local notation "V" => ι → ℂ
local notation "D" => (ι → ℂ) →L[ℂ] ℂ

/-- The space of weight `d` holomorphic functions. -/
def sections (S : Set V) (d : ℕ) : Submodule ℂ (S → ℂ) where
  carrier := {f | (∀ x, HolAt f x) ∧ ∀ (x y : S) (a : ℂ), a ≠ 0 →
    y.val = a • x.val → f y = a ^ d * f x}
  zero_mem' := ⟨fun _ ↦ regAt_const, by simp⟩
  add_mem' {f g} hf hg := ⟨fun x ↦ (hf.1 x).add (hg.1 x),
    fun x y a ha e ↦ by rw [Pi.add_apply, hf.2 x y a ha e, hg.2 x y a ha e]; exact (mul_add ..).symm⟩
  smul_mem' c f hf := ⟨fun x ↦ regAt_const.mul (hf.1 x),
    fun x y a ha e ↦ by rw [Pi.smul_apply, hf.2 x y a ha e]; exact mul_left_comm ..⟩

def restrict (sub : T ⊆ S) (d : ℕ) : sections S d →ₗ[ℂ] sections T d where
  toFun f := ⟨f.val ∘ Set.inclusion sub, fun _ ↦
    (f.property.1 _).comp (regAt_subtype.mpr regAt_subtype_val),
    fun _ _ _ ha e ↦ f.property.2 _ _ _ ha e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def times (S : Set V) (d : ℕ) (L : D) : sections S d →ₗ[ℂ] sections S (d+1) where
  toFun f := ⟨fun x ↦ L x.val * f.val x, fun x ↦ (hol_restrict _ _).mul (f.property.1 x),
    fun x y a ha e ↦ by dsimp only; rw [e, map_smul, f.property.2 x y a ha e, pow_succ, smul_eq_mul]; ring⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ mul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ mul_left_comm ..)

theorem times_val (f : sections S d) (x : S) :
    (times S d L f).val x = L x.val * f.val x := rfl

omit [Fintype ι] in
theorem restrict_val (sub : T ⊆ S) (f : sections S d) (x : T) :
    (restrict sub d f).val x = f.val (Set.inclusion sub x) := rfl

theorem Cone.divide (h : Cone S) (g : Good S L) (f : sections S (d+1))
    (hf : ∀ x : S, L x.val = 0 → f.val x = 0) :
    ∃ q, times S d L q = f ∧
      ∀ x : S, (∀ᶠ y in 𝓝 x, L y.val = 0) → q.val x = 0 := by
  have := h.manifold
  obtain ⟨q, hq, e, hz⟩ := divide_global f.property.1 (hol_restrict L)
    (fun x hx ↦ (g x hx).imp_left surjective_dHol_of_tangent) hf
  refine ⟨⟨q, hq, ?_⟩, Subtype.ext (funext e), hz⟩
  intro x y a ha he
  obtain rfl : y = h.scale a ha x := Subtype.ext he
  have m (z) : L (h.scale a ha z).val = a * L z.val := map_smul L a _
  by_cases hx : ∀ᶠ z in 𝓝 x, L z.val = 0
  · rw [hz x hx, mul_zero]
    apply hz
    rw [← (h.holIsoAt_scale a ha x).map_nhds_eq]
    exact eventually_map.mpr (hx.mono fun z hz ↦ (m z).trans (by rw [hz, mul_zero]))
  refine cancel_dense ((hq _).comp (h.hol_scale a ha x)).continuousAt
    (continuousAt_const.mul (hq x).continuousAt) (.of_forall fun z ↦ ?_) hx
  apply mul_left_cancel₀ ha
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [← mul_assoc, ← m, e, f.property.2 z _ a ha rfl, pow_succ, ← e]
  ring

omit [Fintype ι] in
theorem Cone.finite_zero (h : Cone S) : FiniteDimensional ℂ (sections S 0) := by
  have := h.manifold
  have patch (x : S) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ f : sections S 0,
      (∀ z, ‖f.val z‖ ≤ ‖f.val y‖) → f.val x = f.val y := by
    obtain ⟨e, hx⟩ := hasDim_cdim x
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
    have he := (e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    refine ⟨_, inter_mem (e.open_source.mem_nhds hx) he, fun y hy f hm ↦ ?_⟩
    have hd : DifferentiableOn ℂ (f.val ∘ e.symm) (Metric.ball (e x) r) := fun _ hz ↦
      ((f.property.1 _).comp (e.symm.regAt (hb hz))).analyticAt.differentiableAt.differentiableWithinAt
    have eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
      Metric.isOpen_ball hd hy.2 (by
        intro z _
        simp only [Function.comp_apply, e.left_inv hy.1]
        exact hm _) (Metric.mem_ball_self hr)
    simpa only [Function.comp_apply, const_apply, e.left_inv hx, e.left_inv hy.1] using eq
  choose U hU hg using patch
  obtain ⟨K, hK, hc⟩ := h.cocompact
  obtain ⟨I, -, hi⟩ := hK.elim_nhds_subcover U (fun _ _ ↦ hU _)
  let l : sections S 0 →ₗ[ℂ] I → ℂ := ⟨⟨fun f i ↦ f.val i.val, by intros; rfl⟩, by intros; rfl⟩
  apply FiniteDimensional.of_injective l
  apply (injective_iff_map_eq_zero l).mpr
  intro f hf
  refine Subtype.ext (funext fun x ↦ ?_)
  have ct : Continuous f.val := continuous_iff_continuousAt.mpr fun _ ↦ (f.property.1 _).continuousAt
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn (let ⟨_, hy, _⟩ := hc x; ⟨_, hy⟩) ct.norm.continuousOn
  have hb (z) : ‖f.val z‖ ≤ ‖f.val y‖ := by
    obtain ⟨w, hw, a, ha, e⟩ := hc z
    rw [f.property.2 w z a ha e, pow_zero, one_mul]
    exact hm hw
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp (hi hy)
  have eq : f.val y = 0 := (hg i y hy f hb).symm.trans (congrFun hf ⟨i, hi⟩)
  change f.val x = 0
  simpa [eq] using hb x

theorem Cone.exact (h : Cone S) (g : Good S L) (d : ℕ) :
    Exact (times S d L) (restrict (slice_subset (L := L)) (d+1)) := by
  intro f
  constructor
  · intro hf
    obtain ⟨q, e, -⟩ := h.divide g f fun x hx ↦
      congrFun (congrArg Subtype.val hf) ⟨_, x.property, hx⟩
    exact ⟨q, e⟩
  · rintro ⟨q, rfl⟩
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [restrict_val, times_val, show L _ = 0 from x.property.2, zero_mul]
    rfl

theorem Cone.finite_of_slice (h : Cone S) (g : Good S L)
    (ih : ∀ d, FiniteDimensional ℂ (sections (slice S L) d)) (d : ℕ) :
    FiniteDimensional ℂ (sections S d) := by
  induction d with
  | zero => exact h.finite_zero
  | succ d hd =>
    have := ih (d+1)
    let r := restrict (slice_subset (S := S) (L := L)) (d+1)
    have eq : Exact (times S d L) r.rangeRestrict := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
      exact h.exact g d
    exact Module.Finite.of_exact (f := times S d L) (P := LinearMap.range r)
      (g := r.rangeRestrict) eq r.surjective_rangeRestrict

end Chow

end OAI.NumberTheory.Transcendence.Analytic
