module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.NumberTheory.Langlands.GM.Roots

/-!
# Product cell covers a neighborhood
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


open NormedSpace Filter Topology
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency.types false in
private lemma four_ift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p q r s : E →L[ℂ] A) (hs : ∀ x, ∃ t, p t + q t + r t + s t = x)
    {P : E → Prop} (hp : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ g in 𝓝 (1 : Aˣ), ∃ t, P t ∧
      uexp (p t) * uexp (q t) * uexp (r t) * uexp (s t) = g := by
  let f := (exp ∘ p) * (exp ∘ q) * (exp ∘ r) * (exp ∘ s)
  have d (l : E →L[ℂ] A) : HasStrictFDerivAt (exp ∘ l) l 0 := by
    have e : HasStrictFDerivAt exp (1 : A →L[ℂ] A) (l 0) :=
      by rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    exact e.comp _ l.hasStrictFDerivAt
  have df : HasStrictFDerivAt f (p + q + r + s) 0 := by
    convert! (((d p).mul' (d q)).mul' (d r)).mul' (d s) using 1
    simp; abel
  have hn := df.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  rw [show f 0 = 1 by simp [f]] at hn
  have hh : ∀ᶠ x in 𝓝 1, ∃ t, P t ∧ f t = x := by
    erw [← hn, eventually_map]
    exact hp.mono fun t ht => ⟨t,ht,rfl⟩
  filter_upwards [(Units.continuous_val.tendsto 1).eventually hh] with g hg
  obtain ⟨t,h,e⟩ := hg
  exact ⟨t,h,Units.ext e⟩

lemma HasCut.small_exp (h : HasCut G) :
    ∀ᶠ X in 𝓝 (0 : A), uexp X ∈ G → Tangent G X := by
  obtain ⟨_,_,_,t,ht⟩ := h
  have hc : Continuous t.da := t.daLinear.continuous_of_finiteDimensional
  have h₀ := hc.tendsto 0
  rw [t.da_zero] at h₀
  filter_upwards [h₀.eventually eventually_of_exp_fixed] with X hX hg
  exact ht.tangent fun v hv => hX v (by rw [← t.act_uexp]; exact hv _ hg)

open ContinuousLinearMap

lemma HasCut.cell_ift (h : HasCut G) {L T U : Submodule ℂ A}
    (hlt : L ≤ h.space) (htt : T ≤ h.space) (hut : U ≤ h.space)
    (hs : h.space ≤ L ⊔ T ⊔ U) :
    ∀ᶠ g in 𝓝 (1 : Aˣ), g ∈ G → ∃ x ∈ L, ∃ y ∈ T, ∃ z ∈ U, uexp x * uexp y * uexp z = g := by
  obtain ⟨V,hV⟩ := h.space.exists_isCompl
  let p : (L × T) × U × V →L[ℂ] A := L.subtypeL.comp ((fst ..).comp (fst ..))
  let q : (L × T) × U × V →L[ℂ] A := T.subtypeL.comp ((snd ..).comp (fst ..))
  let r : (L × T) × U × V →L[ℂ] A := U.subtypeL.comp ((fst ..).comp (snd ..))
  let s : (L × T) × U × V →L[ℂ] A := V.subtypeL.comp ((snd ..).comp (snd ..))
  have sur (x : A) : ∃ t, p t + q t + r t + s t = x := by
    have : x ∈ h.space ⊔ V := hV.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨b,hb,u,hu,rfl⟩ := Submodule.mem_sup.mp (hs ha)
    obtain ⟨l,hl,t,ht,rfl⟩ := Submodule.mem_sup.mp hb
    exact ⟨((⟨l,hl⟩,⟨t,ht⟩),⟨u,hu⟩,⟨v,hv⟩),rfl⟩
  have ht := s.continuous.tendsto 0
  rw [map_zero] at ht
  filter_upwards [four_ift p q r s sur (ht.eventually h.small_exp)] with g hg hg'
  obtain ⟨t, ht, rfl⟩ := hg
  have hp : Tangent G (p t) := hlt t.1.1.prop
  have hq : Tangent G (q t) := htt t.1.2.prop
  have hr : Tangent G (r t) := hut t.2.1.prop
  have hm := G.mul_mem (G.mul_mem hp.uexp_mem hq.uexp_mem) hr.uexp_mem
  have hz : s t = 0 :=
    Submodule.disjoint_def.mp hV.disjoint _ (ht ((G.mul_mem_cancel_left hm).mp hg')) t.2.2.prop
  exact ⟨p t, t.1.1.prop, q t, t.1.2.prop, r t, t.2.1.prop, by erw [hz,uexp_zero,mul_one]; rfl⟩
