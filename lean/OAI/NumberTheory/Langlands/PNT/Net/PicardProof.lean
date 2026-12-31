module

import Mathlib.Topology.UrysohnsLemma
public import OAI.NumberTheory.Langlands.PNT.PicardNet.Picard
public import OAI.NumberTheory.Langlands.HeckePNT
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.PNT.Higher
import OAI.NumberTheory.Langlands.PNT.Operations
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Haar.Basic

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral

/-!
# Picard net

P1, net part of `uni:net`. Pull characters back to Hecke
characters; use Stone-Weierstrass on the compact coordinate
(approximating a bump from below).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT
open _root_.Filter Set _root_.MeasureTheory
open scoped Classical

namespace Net

open Langlands

section
variable {G : Type} [CommGroup G] [TopologicalSpace G]

def wave : (G →ₜ* Circle) →* C(G,ℂ) where
  toFun χ := ⟨fun x => χ x, continuous_subtype_val.comp χ.continuous⟩
  map_one' := ContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousMap.ext fun _ => rfl

def alg : Subalgebra ℂ C(G,ℂ) := Algebra.adjoin ℂ (MonoidHom.mrange (wave (G := G)) : Set C(G,ℂ))

theorem mem {f : C(G,ℂ)} :
    f ∈ alg ↔ f ∈ Submodule.span ℂ (MonoidHom.mrange (wave (G := G)) : Set C(G,ℂ)) := by
  change f ∈ alg.toSubmodule ↔ _
  rw [alg,Algebra.adjoin_eq_span,Submonoid.closure_eq]

theorem chosen (χ : G →ₜ* Circle) : wave χ ∈ alg :=
  mem.mpr (Submodule.subset_span ⟨χ,rfl⟩)

def starAlg : StarSubalgebra ℂ C(G,ℂ) where
  __ := alg
  star_mem' {f} h := by
    induction mem.mp h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨χ,rfl⟩ := hf
      have : star (wave χ) = wave (χ⁻¹) :=
        ContinuousMap.ext fun x => (Circle.coe_inv_eq_conj (χ x)).symm
      rw [this]
      exact chosen _
    | zero => rw [star_zero]; exact alg.zero_mem
    | add f g hf hg ih jh =>
      rw [star_add]
      exact alg.add_mem (ih (mem.mpr hf)) (jh (mem.mpr hg))
    | smul c f hf ih =>
      rw [star_smul]
      exact alg.smul_mem (ih (mem.mpr hf)) _

variable [CompactSpace G] [T2Space G]

theorem closure
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : C(G,ℂ)) : f ∈ _root_.closure (alg (G := G) : Set C(G,ℂ)) := by
  change f ∈ (starAlg (G := G)).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  · intro x y hxy
    obtain ⟨χ,ne⟩ := sep x y hxy
    exact ⟨_, ⟨_, chosen χ, rfl⟩, fun e => ne (Subtype.ext e)⟩

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [CompactSpace G] [T2Space G] in
theorem integral_wave (χ : G →ₜ* Circle) :
    ∫ x, wave χ x ∂μ = if χ = 1 then 1 else 0 := by
  split
  · next h => simp [h]
  · next h =>
      by_contra hn
      apply h
      refine ContinuousMonoidHom.ext fun g => Subtype.ext ?_
      have he : wave χ g * ∫ x, wave χ x ∂μ = 1 * ∫ x, wave χ x ∂μ := by
        rw [one_mul, ← integral_const_mul]
        refine Eq.trans ?_ (integral_mul_left_eq_self _ g)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (map_mul (Circle.coeHom.comp χ.toMonoidHom) g x).symm
      exact mul_right_cancel₀ hn he

omit [T2Space G] in
theorem prime {ι : Type} {S : Size ι} (p : ι → G)
    (hp : ∀ χ : G →ₜ* Circle, HasPNT S (fun i => wave χ (p i))
      (if χ = 1 then 1 else 0))
    (f : C(G,ℂ)) (hf : f ∈ alg) :
    HasPNT S (fun i => f (p i)) (∫ x, f x ∂μ) := by
  have hi (g : C(G,ℂ)) : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  replace hf := mem.mp hf
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨χ,rfl⟩ := h
    rw [integral_wave]
    exact hp χ
  | zero =>
    simp only [ContinuousMap.zero_apply, integral_zero]
    exact HasPrimeLaw.zero ..
  | add f g _ _ ih jh =>
    simp only [ContinuousMap.add_apply, integral_add (hi _) (hi _)]
    exact ih.add jh
  | smul c f _ ih =>
    simp only [ContinuousMap.smul_apply, integral_smul]
    exact ih.map (c • ContinuousLinearMap.id ℝ ℂ)

theorem witness {U : Set G} (ho : IsOpen U) (hne : U.Nonempty)
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    ∃ f : C(G,ℂ), f ∈ alg ∧ 0 < (∫ x, f x ∂μ).re ∧ ∀ x ∉ U, (f x).re ≤ 0 := by
  obtain ⟨x,hx⟩ := hne
  have hd : Disjoint Uᶜ {x} := by simpa using hx
  obtain ⟨g,h0,h1,h⟩ := exists_continuous_zero_one_of_isClosed
    ho.isClosed_compl isClosed_singleton hd
  have hi : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 < ∫ x, g x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero g.continuous hi (fun y => (h y).1)
      (show g x ≠ 0 from ((h1 rfl).trans_ne one_ne_zero))
  let ε : ℝ := (∫ x, g x ∂μ) / 3
  have he : 0 < ε := by unfold ε; positivity
  let t : C(G,ℂ) := ⟨fun y => ((g y - ε : ℝ) : ℂ), by fun_prop⟩
  obtain ⟨f,hf,dist⟩ := Metric.mem_closure_iff.mp (closure sep t) ε he
  have close (y) : |g y - ε - (f y).re| ≤ ε := by
    rw [dist_eq_norm] at dist
    exact (Complex.abs_re_le_norm ((t-f) y)).trans (((t-f).norm_coe_le_norm y).trans dist.le)
  refine ⟨f,hf,?_,?_⟩
  · have hfi : Integrable f μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ < ∫ x, g x - 2*ε ∂μ := by
        rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
        unfold ε
        linarith
      _ ≤ ∫ x, (f x).re ∂μ := by
        refine integral_mono (hi.sub (integrable_const _)) hfi.re (fun y => ?_)
        change g y - 2 * ε ≤ (f y).re
        linarith [(abs_le.mp (close y)).2]
      _ = _ := integral_re hfi
  · intro y hy
    have hgy : g y = 0 := h0 hy
    linarith [(abs_le.mp (close y)).1]

variable {F : Type} [Field F] [NumberField F]

omit μ in
theorem find_prime (p : FinPlace F → G)
    (hp : ∀ χ : G →ₜ* Circle, HasPNT (ideals F) (fun v => wave χ (p v))
      (if χ = 1 then 1 else 0))
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    {U : Set G} (ho : IsOpen U) (hne : U.Nonempty)
    {s : Set (FinPlace F)} (hs : s ∈ degreeOne F)
    {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, ∃ v ∈ s, v.q = v.p.val ∧ Real.log v.q ∈ Ioo (t+a) (t+b) ∧ p v ∈ U := by
  let ν : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  obtain ⟨f,hf,pos,neg⟩ := witness ν ho hne sep
  let w (v : FinPlace F) := if v ∈ s ∧ v.q = v.p.val then (f (p v)).re else 0
  have hw : HasPNT (ideals F) w (∫ x, f x ∂ν).re := by
    refine ((prime ν p hp f hf).map Complex.reCLM).congr_degreeOne (D := ‖f‖) ?_ ?_
    · filter_upwards [hs, eventually_degreeOne] with v h hv
      exact ite_eq_left ⟨h,hv⟩
    · intro v hv
      have he : w v = 0 := ite_eq_right fun h => hv h.2
      rw [he, zero_sub, norm_neg]
      exact (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm _)
  let z t := Ioo (t+a) (t+b)
  have lim := hw.mass_window a b z (fun t => .Ioo (by linarith))
  filter_upwards [lim.eventually (lt_mem_nhds (mul_pos (sub_pos.mpr hab) pos))] with t ht
  by_contra hn
  refine ht.not_ge (Finset.sum_nonpos (fun v hv => ?_))
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg ((ideals F).L_pos v).le
    ((ideals F).pos v).le) ?_
  unfold w
  split
  · next h =>
      refine neg _ (fun e => hn ⟨v,h.1,h.2,?_,e⟩)
      exact ((ideals F).mem_window bddAbove_Ioo).mp hv
  · exact le_rfl

end

public theorem picard [HeckePNT]
    {F : Type} [Field F] [NumberField F]
    [CompactSpace (PicZero F)] [T2Space (PicZero F)] [BorelSpace (PicZero F)]
    (sep : ∀ x y : PicZero F, x ≠ y → ∃ χ : PicZero F →ₜ* Circle, χ x ≠ χ y)
    (split : ∀ x, IdeleClass.modulus F (IdeleClass.split F x) = x)
    {U : Set (PicZero F)} (ho : IsOpen U) (hne : U.Nonempty)
    {s : Set (FinPlace F)} (hs : s ∈ degreeOne F)
    {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, ∃ v ∈ s,
      v.q = v.p.val ∧ Real.log v.q ∈ Ioo (t+a) (t+b) ∧ PicZero.prime v ∈ U := by
  refine find_prime PicZero.prime ?_ sep ho hne hs hab
  intro χ
  let inc : Circle →ₜ* ℂˣ := ⟨Circle.toUnits, 
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  let ψ : HeckeChar F := inc.comp (χ.comp (PicZero.mk F))
  have hu : ψ.IsUnitary := fun x => Circle.norm_coe _
  have hp (h : ψ.IsNormPow) : ψ = 1 := by
    obtain ⟨z,h⟩ := h
    refine ContinuousMonoidHom.ext fun x => ?_
    let t := IdeleClass.modulus F x
    have e : ψ x = ψ (IdeleClass.split F t) := by
      apply Units.ext
      rw [h, HeckeChar.coe_normPow, HeckeChar.coe_normPow, split]
    change ψ x = 1
    rw [e]
    change inc (χ (PicZero.mk F _)) = _
    rw [PicZero.mk_split, map_one, map_one]
  have trivial_iff : χ = 1 ↔ ψ = 1 := by
    constructor
    · intro h
      refine ContinuousMonoidHom.ext fun x => ?_
      change inc (χ _) = 1
      rw [h]
      exact map_one inc
    · intro h
      refine ContinuousMonoidHom.ext fun y => ?_
      obtain ⟨x,rfl⟩ := PicZero.mk_surjective F y
      apply Subtype.ext
      change (ψ x : ℂ) = 1
      rw [h]; rfl
  have val : (fun v => wave χ (PicZero.prime v)) = ψ.atPrime := by
    funext v
    have unram : (ψ.localComponent v.toPlace).Unramified := by
      intro x hx
      have hz : ordInt x.val = 0 := by
        rw [← WithTop.coe_eq_coe, coe_ordInt x.ne_zero]
        exact ord_eq_zero.mpr hx
      change inc (χ (PicZero.mk F (IdeleClass.single v.toPlace x))) = 1
      rw [PicZero.mk_single_finite, hz, zpow_zero, map_one, map_one]
    rw [HeckeChar.atPrime, unram.roots_eq, Multiset.sum_singleton]
    rfl
  simpa only [val, trivial_iff] using HeckePNT.character ψ hu hp

end OAI.NumberTheory.Langlands.PNT.Net
