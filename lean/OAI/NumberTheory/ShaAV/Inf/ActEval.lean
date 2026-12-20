module

public import OAI.NumberTheory.ShaAV.Inf.Action
public import OAI.NumberTheory.ShaAV.Inf.Fraction

/-!
# Transporting evaluation along conjugation
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X map eval

variable {X : PV} {σ : Type*} {K L : Amb} {g : AutC} {p : X.Arc σ}

variable {f f' : X → ℂ}

private lemma transferFraction (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) {x : X}
    {P Q : MvPolynomial X.ι ℂ} (h' : IsFraction X (X.act g x) f' (P,Q)) :
    IsFraction X x f (MvPolynomial.map (g.symm : ℂ →+* ℂ) P,
      MvPolynomial.map (g.symm : ℂ →+* ℂ) Q) := by
  simp only [IsFraction] at h' ⊢
  obtain ⟨⟨d,hp,hq⟩, hx, he⟩ := h'
  refine ⟨⟨d,hp.map _, hq.map _⟩, ?_, ?_⟩
  · simpa only [act_ev hg, ne_eq, map_eq_zero] using hx
  · funext y
    apply g.injective
    rw [Pi.mul_apply, map_mul, ← act_ev hg, ← h, ← act_ev hg]
    exact congrFun he _

private lemma transferFraction_exists (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) {x : X}
    (h' : X.RegAt (X.act g x) f') : X.RegAt x f := by
  rw [regAt_iff_exists_fraction] at h' ⊢
  obtain ⟨⟨P,Q⟩, h'⟩ := h'
  exact ⟨_, transferFraction hg h h'⟩

/-- Evaluation commutes with conjugation for regular functions, and in fact
for all functions (by our default convention outside their regular locus). -/
lemma act_eval (p : X.Arc σ) (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) :
    (p.act g).eval f' = MvPowerSeries.map (g : ℂ →+* ℂ) (p.eval f) := by
  by_cases h' : X.RegAt (p.act g).base f'
  · obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction h'
    rw [(p.act g).eval_eq hp hq hx he, act_aeval p hg, act_aeval p hg]
    rw [act_base p hg] at hx
    have h'' := transferFraction hg h (x := p.base) (P := P) (Q := Q)
      ⟨⟨d,hp,hq⟩, hx, he⟩
    simp only [IsFraction] at h''
    obtain ⟨⟨_,hp',hq'⟩, hx', he'⟩ := h''
    rw [p.eval_eq hp' hq' hx' he', map_mul, map_series_inverse]
  · rw [(p.act g).eval_of_not_regAt h', p.eval_of_not_regAt,
      act_base p hg, map_series_algebraMap, h]
    intro he
    apply h'
    apply transferFraction_exists (f' := f) hg.inv
    · intro x
      apply g.injective
      rw [← h, hg.act_act_inv]
      exact (g.apply_symm_apply _).symm
    · rwa [act_base p hg, hg.act_inv_act]

lemma act_form (p : X.Arc σ) (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) (d : ℕ) :
    (p.act g).form d f' = MvPowerSeries.map (g : ℂ →+* ℂ) (p.form d f) := by
  unfold form
  apply act_eval _ hg
  intro x
  rw [act_base p hg, act_lead hg, hg.coord_act, h, map_div₀, map_pow]

lemma Rat.eval (hp : p.Rat K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) :
    ∀ d, MvPowerSeries.coeff d (p.eval f) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← act_eval p (h hg) (hf g hg), hp.act hg]

lemma Rat.form (hp : p.Rat K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) (n : ℕ) :
    ∀ d, MvPowerSeries.coeff d (p.form n f) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← act_form p (h hg) (hf g hg), hp.act hg]

end SAV.PV.Inf
