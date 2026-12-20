module

public import OAI.NumberTheory.ShaAV.Twist.Bounds
public import OAI.NumberTheory.ShaAV.Line.Reembed

/-!
# Reduction to unbounded periods

When the action comes from an abelian variety, apply finite-level descent.
To verify its hypotheses we may freely choose a standard reembedding.
-/

public section
noncomputable section
namespace SAV.GAction

open OAI.NumberTheory.ShaFiniteness Filter

variable {Z : Type*} [AddCommGroup Z] {F : Amb}
  (A : GAction F Z) (X : AV) (d : X.Defined F) (f : Z ≃+ X)
  (hf : ∀ g z, f (A.act g z) = X.act g.val (f z))
include d hf

variable [ReembedKit]

lemma via_standard :
    ∃ (Y : AV) (_ : Y.Standard) (d' : Y.Defined F) (f' : Z ≃+ Y),
      ∀ g z, f' (A.act g z) = (Y.auto d').act g (f' z) := by
  obtain ⟨Y, e, _, _, std, he⟩ := reembed X
  refine ⟨Y, std, fun g hg => (he g (d hg)).1, f.trans e, fun g z => ?_⟩
  change e (f _) = Y.act _ _
  rw [hf]
  exact (he _ (d g.property)).2 _

variable [NumberField F] [MetricKit]

lemma cofinite_inertiaGood : ∀ᶠ p in cofinite, A.InertiaGood p := by
  obtain ⟨Y, _, d', e, he⟩ := A.via_standard X d f hf
  refine (Y.cofinite_inertiaGood d').mono ?_
  intro p good m prime q x hx g hg hm
  apply e.injective
  rw [he]
  exact good prime (hx.map e he) g hg (by rw [← he, ← map_sub, ← map_nsmul, hm, map_zero])

/-- If unbounded periods have been ruled out, only finitely many classes occur. -/
theorem finite_classes [TorusKit] (h : ¬ (X.auto d).Unbounded) :
    (Set.range (Twist.toClass (A := A))).Finite := by
  obtain ⟨Y, _, d', e, he⟩ := A.via_standard X d f hf
  have reg : A.Regular := (Y.auto_regular d').of_iso e he
  have fin : A.LevelFinite := (Y.cheapSplit d').levelFinite.of_injective e e.injective he
  exact fin.finite_classes reg (fun u => h (u.via_iso f hf))

end SAV.GAction
