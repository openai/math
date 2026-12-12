module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Basic

/-! # Meromorphic identity principle

Convenience API for the complex plane.
* `mero_eq` propagate punctured identity
* `meroNF_ext` if functions in normal form
* `mero_extend` version on codiscrete filter
-/

public section
open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {f g : ℂ → ℂ} {x : ℂ}

lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))

lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)

lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds

lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)

lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)

lemma codiscrete_iff (p : ℂ → Prop) :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  change {z | p z} ∈ codiscreteWithin univ ↔ ∀ x, {z | p z} ∈ 𝓝[≠] x
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]

lemma mero_extend (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscrete ℂ] g :=
  (codiscrete_iff _).mpr (mero_eq hf hg h)

lemma mero_at (h : f =ᶠ[codiscrete ℂ] g) (x) : f =ᶠ[𝓝[≠] x] g :=
  (codiscrete_iff _).mp h x

lemma mero_nonzero (hf : MeromorphicOn f univ) (h : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_iff _).mpr fun y =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ (mem_univ y))).mp
      (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ y) h)

end OAI.NumberTheory.Transcendence.Arith.Thesis
