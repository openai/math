module

public import OAI.NumberTheory.Transcendence.Geo.An.NoethSpec
public import OAI.NumberTheory.Transcendence.Geo.An.Weierstrass
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart

import OAI.NumberTheory.Transcendence.Geo.An.HolDiff
import OAI.NumberTheory.Transcendence.Geo.An.Henselian
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherianity on manifolds

Use Weierstrass division to reduce an ideal containing a nonzero germ
to fewer variables.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology Set HolRing

section algebra

variable {R A : Type*} [CommRing R] [CommRing A]

theorem division_implies [IsNoetherianRing R]
    (h : ∀ f : A, f ≠ 0 → ∃ (φ : R →+* A) (n : ℕ) (b : Fin n → A),
      ∀ g : A, ∃ q, ∃ r : Fin n → R, g = f * q + ∑ i, φ (r i) * b i) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases eq_or_ne I ⊥ with rfl|hne
  · exact Submodule.fg_bot
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨φ,n,b,e⟩ := h f hf0
  let := φ.toAlgebra
  let P := A ∙ f
  apply Submodule.fg_of_fg_map_of_fg_inf_ker P.mkQ
  swap
  · rw [Submodule.ker_mkQ, inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)]
    exact Submodule.fg_span_singleton f
  have hspan : Submodule.span R (range (P.mkQ ∘ b)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g⟩ -
    obtain ⟨q,r,rfl⟩ := e g
    have e0 : P.mkQ (f * q) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr
        ⟨q, mul_comm _ _⟩)
    change P.mkQ _ ∈ _
    rw [map_add, e0, zero_add, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [show φ (r i) * b i = r i • b i from rfl, LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  have : Module.Finite R (A ⧸ P) :=
    ⟨hspan ▸ Submodule.fg_span (finite_range _)⟩
  have : IsNoetherian A (A ⧸ P) :=
    isNoetherian_of_tower R (isNoetherian_of_isNoetherianRing_of_finite ..)
  exact IsNoetherian.noetherian _

end algebra

variable {X Y : Type*} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y] {x : X}

public theorem holGerm_sum {ι : Type*} [Fintype ι] {f : ι → X → ℂ} (h : ∀ i, HolAt (f i) x) :
    holGerm x (fun y => ∑ i, f i y) = ∑ i, holGerm x (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [holGerm_add (h i) (RegAt.sum fun j _ => h j), ih]

public theorem HolOs.noetherian_of_retraction {f : X → Y} {g : Y → X} {y : Y}
    (hf : HolAt f x) (h : f x = y) (hg : HolAt g y)
    (he : g ∘ f =ᶠ[𝓝 x] id) (hY : IsNoetherianRing (HolOs y)) :
    IsNoetherianRing (HolOs x) := by
  subst y
  refine isNoetherianRing_of_surjective _ _ (pull f hf).toRingHom fun a =>
    ⟨holGerm _ (a.rep ∘ g), ?_⟩
  have hx : g (f x) = x := he.self_of_nhds
  have hrep : HolAt a.rep (g (f x)) := by rw [hx]; exact a.holAt_rep
  exact (pull_holGerm f hf (hrep.comp hg)).trans
    ((holGerm_congr (he.fun_comp a.rep)).trans a.holGerm_rep)

namespace Shear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def S (v : E) (z : E × ℂ) : E × ℂ := (z.1 + z.2 • v, z.2)

@[simp] theorem S_zero (v : E) : S v 0 = 0 := by simp [S]

@[simp] theorem S_neg (v : E) (z) : S v (S (-v) z) = z := by simp [S]

theorem an (v : E) : AnalyticAt ℂ (S v) 0 :=
  (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)).prod analyticAt_snd

variable [NormedSpace ℝ E]

open Metric in
theorem exists_good {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hne : ∃ᶠ z in 𝓝 0, f z ≠ 0) : ∃ (v : E) (n : ℕ),
    analyticOrderAt (fun z => f (S v (0,z))) 0 = n := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ f (ball 0 r) := fun _ hz => h hz
  obtain ⟨y,hy,hyb⟩ := (hne.and_eventually (ball_mem_nhds 0 hr)).exists
  have hfreq : ∃ᶠ z in 𝓝 y, z.2 ≠ 0 :=
    mem_closure_iff_frequently.mp ((dense_compl_singleton 0).preimage isOpenMap_snd y)
  obtain ⟨⟨a,b⟩,(hb : b ≠ 0),hab,hfne⟩ := (hfreq.and_eventually
    ((isOpen_ball.eventually_mem hyb).and ((ha y hyb).continuousAt.eventually_ne hy))).exists
  let v := b⁻¹ • a
  let L := (ContinuousLinearMap.toSpanSingleton ℂ v).prod (ContinuousLinearMap.id ℂ ℂ)
  have hL : (fun z => f (S v (0,z))) = f ∘ L := by
    ext z
    rw [S, zero_add]
    rfl
  have Lb : L b = (a,b) := Prod.ext (smul_inv_smul₀ hb a) rfl
  suffices hn : analyticOrderAt (f ∘ L) 0 ≠ ⊤ by
    obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp hn
    exact ⟨v,n,hL.symm ▸ e.symm⟩
  intro e
  have h : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' ball 0 r) := fun _ hz =>
    (ha _ hz).comp (L.analyticAt _)
  have h0 := h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_ball _ _).linear_preimage (L.restrictScalars ℝ).toLinearMap).isPreconnected
    (by simpa using hr) (analyticOrderAt_eq_top.mp e)
  exact hfne (by simpa [Lb] using h0 (show b ∈ L ⁻¹' ball 0 r by simpa [Lb] using hab))

variable [FiniteDimensional ℂ E] [Plots E] [IsHolModel E]

theorem step [IsNoetherianRing (HolOs (0 : E))] :
    IsNoetherianRing (HolOs (0 : E × ℂ)) := by
  have := FiniteDimensional.complete ℂ E
  refine division_implies (R := HolOs (0 : E)) fun f hf => ?_
  obtain ⟨v,n,hn⟩ := exists_good f.holAt_rep.analyticAt (by
    by_contra! e
    exact hf (by simpa using (holGerm_congr (g := fun _ => 0) e)))
  let π (z) := (S (-v) z).1
  have hπ : HolAt π 0 := holAt_iff.mpr (analyticAt_fst.comp (an _))
  have π0 : π 0 = 0 := by simp [π]
  refine ⟨(HolOs.pull' π hπ π0).toRingHom, n,
    fun i => holGerm 0 (fun z => z.2 ^ i.val), fun g => ?_⟩
  obtain ⟨q,r,hq,hr,e⟩ := weierstrass_division
    (f.holAt_rep.analyticAt.comp_of_eq (an v) (S_zero _))
    (g.holAt_rep.analyticAt.comp_of_eq (an v) (S_zero _)) hn
  refine ⟨holGerm 0 (q ∘ S (-v)), fun i => holGerm 0 (r i), ?_⟩
  have hq' : HolAt (q ∘ S (-v)) 0 := holAt_iff.mpr (hq.comp_of_eq (an _) (S_zero _))
  have hri (i) : HolAt (r i ∘ π) 0 :=
    (show HolAt (r i) (π 0) by rw [π0]; exact holAt_iff.mpr (hr i)).comp hπ
  have hi (i : Fin n) : HolAt (fun z : E × ℂ => z.2 ^ i.val) 0 :=
    holAt_iff.mpr (analyticAt_snd.pow _)
  have e' : g.rep =ᶠ[𝓝 0] fun z =>
      f.rep z * (q ∘ S (-v)) z + ∑ i, (r i ∘ π) z * z.2 ^ i.val := by
    have h := (an (-v)).continuousAt.tendsto
    rw [S_zero] at h
    filter_upwards [h.eventually e] with z hz
    simp only [Function.comp_apply, S_neg] at hz
    exact hz
  rw [← g.holGerm_rep, holGerm_congr e',
    holGerm_add (f.holAt_rep.mul hq') (RegAt.sum fun i _ => (hri i).mul (hi i)),
    holGerm_mul f.holAt_rep hq', f.holGerm_rep,
    holGerm_sum (fun i => (hri i).mul (hi i))]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [holGerm_mul (hri i) (hi i), ← HolOs.pull'_holGerm π hπ π0 (holAt_iff.mpr (hr i))]
  rfl

end Shear

theorem noeth_cn (n : ℕ) (p : Cn n) : IsNoetherianRing (HolOs p) := by
  induction n with
  | zero =>
    refine isNoetherianRing_of_surjective _ _ (algebraMap ℂ _) fun a => ⟨a.rep p, ?_⟩
    exact (holGerm_const _).symm.trans
      ((holGerm_congr (.of_forall fun _ => congrArg _ (Subsingleton.elim ..))).trans
        a.holGerm_rep)
  | succ n ih =>
    let e : Cn (n+1) ≃L[ℂ] Cn n × ℂ :=
      .ofFinrankEq (by simp [Cn, Module.finrank_prod])
    have := ih 0
    exact HolOs.noetherian_of_retraction (f := fun z => e (z - p))
      (g := fun w => e.symm w + p)
      (holAt_of_analyticAt ((e.analyticAt _).comp (analyticAt_id.sub analyticAt_const)))
      (by simp)
      (holAt_of_analyticAt ((e.symm.analyticAt _).add analyticAt_const))
      (.of_forall fun _ => by simp) Shear.step

public theorem HasDim.noetherian_holOs {n} (h : HasDim x n) :
    IsNoetherianRing (HolOs x) := by
  obtain ⟨e,he⟩ := h
  exact HolOs.noetherian_of_retraction (e.regAt he) rfl
    (e.symm.regAt (e.map_source he)) (e.eventually_left_inv he) (noeth_cn n _)

public instance [CManifold X] : IsNoetherianRing (HolOs x) :=
  (hasDim_cdim x).noetherian_holOs

public theorem HolOs.maximalIdeal_eq {ι : Type} [Finite ι] (c : ι → ℂ) :
    IsLocalRing.maximalIdeal (HolOs c) =
      Ideal.span (range fun i => holGerm c fun y => y i - c i) := by
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro a ha
    have : op a.rep (coord c) - op a.rep (algebraMap ℂ _ ∘ c)
        ∈ Ideal.span (range fun i => holGerm c fun y => y i - c i) := by
      apply op_sub_mem
      intro i
      refine Ideal.subset_span ⟨i,?_⟩
      dsimp only
      rw [holGerm_sub (x := c) (f := fun y => y i) (regAt_apply i) regAt_const, holGerm_const]
      rfl
    rwa [op_coord_rep, op_algebraMap a.holAt_rep.analyticAt, rep_self,
      (mem_maximalIdeal_iff _).mp ha, map_zero, sub_zero] at this
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_maximalIdeal_iff _).mpr
      ((value_holGerm ((regAt_apply i).sub regAt_const)).trans (sub_self _))

public theorem NoethGerms.assemblyStep : NoethGerms where
  isNoetherianRing {ι} _ x := by
    let := Fintype.ofFinite ι
    infer_instance
  maximalIdeal_eq := HolOs.maximalIdeal_eq

end OAI.NumberTheory.Transcendence.Analytic
