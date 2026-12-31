module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Product of two means and extensionality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean

open Set Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable [CompactSpace X]

lemma continuous_onC (m : Mean X) : Continuous m.onC :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_onC tendsto_const_nhds tendsto_id

lemma ext_of_mul (m n : Mean X) (P : (X → ℝ) → Prop) (one : P (fun _ => 1))
    (mul : ∀ f g, P f → P g → P (f * g))
    (sep : ∀ x y : X, (∀ f, Continuous f → P f → f x = f y) → x = y)
    (eq : ∀ f, Continuous f → P f → m.expect f = n.expect f) :
    m = n := by
  let S : Submonoid C(X, ℝ) :=
    { carrier := {f | P f}
      one_mem' := one
      mul_mem' := mul _ _ }
  let A := Algebra.adjoin ℝ (S : Set C(X, ℝ))
  have h : A.SeparatesPoints := by
    intro x y h
    by_contra! hn
    exact h (sep x y fun f cf hf => hn f ⟨⟨f, cf⟩, Algebra.subset_adjoin hf, rfl⟩)
  have sub : (A : Set C(X, ℝ)) ⊆ {f | m.onC f = n.onC f} := by
    intro f hf
    change f ∈ (Algebra.adjoin _ _).toSubmodule at hf
    change m.onC f = n.onC f
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
    induction hf using Submodule.span_induction with
    | mem g hg => rw [← expect_coe, ← expect_coe]; exact eq g g.continuous hg
    | zero => exact (map_zero m.linearC).trans (map_zero n.linearC).symm
    | add _ _ _ _ h₁ h₂ => rw [addC, addC, h₁, h₂]
    | smul _ _ _ h => rw [smulC, smulC, h]
  exact onC_injective (funext fun f =>
    closure_minimal sub (isClosed_eq m.continuous_onC n.continuous_onC)
      (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A h f))

lemma sep [T2Space X] (x y : X) (h : ∀ f : X → ℝ, Continuous f → f x = f y) : x = y := by
  by_contra hxy
  obtain ⟨f, z, o, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.mpr hxy)
  exact zero_ne_one' ℝ ((z (mem_singleton x)).symm.trans
    ((h f f.continuous).trans (o (mem_singleton y))))

variable [CompactSpace Y]

def prod (m : Mean X) (n : Mean Y) : Mean (X × Y) where
  onC f := m.expect fun x => n.expect fun y => f (x, y)
  addC f g := by simp only [ContinuousMap.add_apply, expect_add]
  smulC a f := by simp only [ContinuousMap.smul_apply, smul_eq_mul, expect_const_mul]
  constC a := by simp
  nonnegC f h := m.nonneg (n.continuous_mean f.continuous)
    (fun x => n.nonneg (f.continuous.comp (continuous_const.prodMk continuous_id))
      (fun _ => h _))

section
omit [CompactSpace X]

lemma expect_prod (m : Mean X) (n : Mean Y) {f : X × Y → ℝ} (cf : Continuous f) :
    (m.prod n).expect f = m.expect fun x => n.expect fun y => f (x, y) :=
  expect_coe (m.prod n) ⟨f, cf⟩

lemma expect_prod_mul (m : Mean X) (n : Mean Y) {f : X → ℝ} {g : Y → ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    (m.prod n).expect (fun p => f p.1 * g p.2) = m.expect f * n.expect g := by
  rw [expect_prod]
  · simp only [expect_const_mul, expect_mul_const]
  · exact (cf.comp continuous_fst).mul (cg.comp continuous_snd)

lemma Full.prod {m : Mean X} {n : Mean Y} (hm : m.Full) (hn : n.Full) : (m.prod n).Full := by
  rintro f cf hf ⟨⟨x,y⟩, h⟩
  rw [expect_prod _ _ cf]
  have c (x : X) : Continuous fun y => f (x,y) :=
    cf.comp (continuous_const.prodMk continuous_id)
  exact hm _ (n.continuous_mean cf) (fun x => n.nonneg (c x) (fun _ => hf _))
    ⟨x, hn _ (c x) (fun _ => hf _) ⟨y,h⟩⟩

end

variable [T2Space X] [T2Space Y]

lemma ext_prod (m n : Mean (X × Y))
    (h : ∀ (f : X → ℝ) (g : Y → ℝ), Continuous f → Continuous g →
      m.expect (fun p => f p.1 * g p.2) = n.expect (fun p => f p.1 * g p.2)) : m = n := by
  apply ext_of_mul m n (fun a => ∃ f g, Continuous f ∧ Continuous g ∧
    a = fun p => f p.1 * g p.2)
  · exact ⟨_, _, continuous_const, continuous_const, funext fun _ => (one_mul _).symm⟩
  · rintro _ _ ⟨_,_,cf,cg,rfl⟩ ⟨_,_,cf',cg',rfl⟩
    exact ⟨_, _, cf.mul cf', cg.mul cg', funext fun _ => mul_mul_mul_comm ..⟩
  · intro x y he
    exact Prod.ext (sep _ _ fun _ cf => he _ (cf.comp continuous_fst)
      ⟨_, _, cf, continuous_const, funext fun _ => (mul_one _).symm⟩)
      (sep _ _ fun _ cg => he _ (cg.comp continuous_snd)
        ⟨_, _, continuous_const, cg, funext fun _ => (one_mul _).symm⟩)
  · rintro _ _ ⟨_,_,cf,cg,rfl⟩; exact h _ _ cf cg

lemma prod_swap (m : Mean X) (n : Mean Y) :
    (m.prod n).map Prod.swap continuous_swap = n.prod m := by
  apply ext_prod
  intro f g cf cg
  rw [expect_prod_mul _ _ cf cg, expect_map]
  · simpa only [mul_comm (g _), mul_comm (m.expect g)] using! expect_prod_mul m n cg cf
  · exact (cf.comp continuous_fst).mul (cg.comp continuous_snd)

lemma swap (m : Mean X) (n : Mean Y) {f : X → Y → ℝ}
    (cf : Continuous (Function.uncurry f)) :
    m.expect (fun x => n.expect fun y => f x y) = n.expect fun y => m.expect fun x => f x y := by
  calc
    _ = (m.prod n).expect (Function.uncurry f) := (expect_prod m n cf).symm
    _ = _ := by
      rw [← n.prod_swap m, expect_map _ _ _ cf]
      exact expect_prod n m (cf.comp continuous_swap)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
