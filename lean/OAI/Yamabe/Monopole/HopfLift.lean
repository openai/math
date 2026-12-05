module
public import OAI.Yamabe.Monopole.SmoothHomotopy
public import OAI.Yamabe.Monopole.GaugeCoverGroup
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

namespace Yamabe.Monopole.UniversalGaugeCover
open Manifolds
open scoped unitInterval

variable {k : ℕ∞}

private lemma combine {X : Type*} [TopologicalSpace X] [Space X] {f g : X → UniversalGaugeCover}
    (sf : Smooth k (fun x => last (f x))) (sg : Smooth k (fun x => last (g x)))
    (h : Fin 3 → ℝ × X → Sp1)
    (sh : ∀ i, Smooth k (h i) ∧ (∀ t ≤ 0, ∀ x, h i (t,x) = pr i (f x)) ∧
      ∀ t ≥ 1, ∀ x, h i (t,x) = pr i (g x)) :
    ∃ H : ℝ × X → UniversalGaugeCover, Smooth k H ∧ (∀ t ≤ 0, ∀ x, H (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, H (t,x) = g x := by
  let r (z : ℝ × X) := Real.smoothTransition z.1
  have sr : Smooth k r := (Smooth.of_contDiff Real.smoothTransition.contDiff).comp smooth_fst
  refine ⟨fun z => mk (fun i => h i z)
    ((1-r z)*last (f z.2) + r z*last (g z.2)), ?_, ?_, ?_⟩
  · exact smooth_iff.mpr ⟨fun i => (sh i).1,
      ((smooth_const.sub sr).mul (sf.comp smooth_snd)).add (sr.mul (sg.comp smooth_snd))⟩
  · intro t ht x
    exact ext (fun i => (sh i).2.1 t ht x) (by simp [r, Real.smoothTransition.zero_of_nonpos ht])
  · intro t ht x
    exact ext (fun i => (sh i).2.2 t ht x) (by simp [r, Real.smoothTransition.one_of_one_le ht])

public theorem hopf_smooth (f : Sp1 → UniversalGaugeCover) (sf : Smooth k f) :
    ∃ (m : Fin 3 → ℤ) (h : ℝ × Sp1 → UniversalGaugeCover),
      Smooth k h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = mk (fun i => x ^ m i) 0 := by
  choose m h sh using fun i => Sp1.hopf_smooth _ ((smooth_iff.mp sf).1 i)
  exact ⟨m, combine (g := fun x => mk (fun i => x ^ m i) 0) (smooth_iff.mp sf).2 smooth_const h sh⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  {p : UniversalGaugeCover →G G} (hp : p.IsCover)

include hp

public theorem hopf_quot (f : Sp1 → G) (sf : Smooth k f) :
    ∃ (m : Fin 3 → ℤ) (h : ℝ × Sp1 → G),
      Smooth k h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = p (mk (fun i => x ^ m i) 0) := by
  obtain ⟨g, sg, e⟩ := hp.exists_lift sf
  obtain ⟨m, h, sh, l, r⟩ := hopf_smooth g sg
  exact ⟨m, p ∘ h, (p.smooth.of_le le_top).comp sh,
    fun t ht x => (congrArg p (l t ht x)).trans (e x), fun t ht x => congrArg p (r t ht x)⟩

public theorem smooth_homotopy_quot
    {f g : Sp1 → G} (sf : Smooth k f) (sg : Smooth k g)
    {H : I × Sp1 → G} (c : Continuous H)
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    ∃ h : ℝ × Sp1 → G, Smooth k h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = g x := by
  obtain ⟨f', sf', e₀⟩ := hp.exists_lift sf
  obtain ⟨H', c', l, w⟩ := hp.cover.homotopy_lift c sf'.continuous
    (fun x => (e₀ x).trans (h₀ x).symm)
  let g' (x) := H' (1,x)
  have cg' : Continuous g' := c'.comp (continuous_const.prodMk continuous_id)
  have e₁ : p ∘ g' = g := funext fun x => (w _).trans (h₁ x)
  have sg' : Smooth k g' := (hp.smooth_iff cg').mp (e₁.symm ▸ sg)
  choose h sh using fun i => Sp1.smooth_homotopy_sp1
    ((smooth_iff.mp sf').1 i) ((smooth_iff.mp sg').1 i) ((continuous_pr i).comp c')
    (fun x => congrArg (pr i) (l x)) (fun _ => rfl)
  obtain ⟨K, sK, u, v⟩ := combine (smooth_iff.mp sf').2 (smooth_iff.mp sg').2 h sh
  exact ⟨p ∘ K, (p.smooth.of_le le_top).comp sK,
    fun t ht x => (congrArg p (u t ht x)).trans (e₀ x),
    fun t ht x => (congrArg p (v t ht x)).trans (congrFun e₁ x)⟩

end Yamabe.Monopole.UniversalGaugeCover

end OAI
