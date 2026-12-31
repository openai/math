module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape

/-! Cheap majorants of unit slabs (via the tiny energy result). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Sky

def Tiny (K : Sky) (m : ℝ) : Prop :=
  ∀ t ≥ m, ∀ u : ℝ, ∃ f : Profile K.G,
    K.Regular f ∧
    (∀ z : K.Z, z.1.toAdd ∈ Set.Icc u (u+1) → 1 ≤ f z) ∧
    f.mass ≤ m ∧ f.moment ≤ m * Real.exp u ∧
    (∀ z, f z ≠ 0 → |z.1.toAdd-u| ≤ t) ∧
    (K.energy f).toReal ≤ Real.exp (u - 100*t)

theorem Tiny.mono {K : Sky} {m m' : ℝ} (h : K.Tiny m) (hle : m ≤ m') : K.Tiny m' := by
  intro t ht u
  obtain ⟨f,h1,h2,h3,h4,h5⟩ := h t (hle.trans ht) u
  exact ⟨f,h1,h2,h3.trans hle,h4.trans (by gcongr),h5⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Sky
