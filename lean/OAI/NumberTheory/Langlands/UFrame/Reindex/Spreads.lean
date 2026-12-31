module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Spreading indices before an operation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame.Reindex

variable {I L : Type} {H : I → Type} {J : L → Type}
  {U : UFrame I} {V : ∀ i, UFrame (H i)}
  {W : UFrame L} {Z : ∀ i, UFrame (J i)}

/-- Spread an outer reindex via inner reindexes. -/
abbrev spreads (r : W.Reindex U) (f : ∀ i, (Z i).Reindex (V (r i))) :
    (W.bind Z).Reindex (U.bind V) where
  toFun x := ⟨r x.1,f x.1 x.2⟩
  tendsto' := by
    intro s h
    apply (eventually_bind W).mpr
    exact (r.tendsto.eventually ((eventually_bind U).mp h)).mono fun i => (f i).tendsto.eventually

/-- Sample an outer index before an inner operation. -/
abbrev spreadsSample (r : (W.bind Z).Reindex U) (V : ∀ i, UFrame (H i)) :
    (W.bind (fun i => (Z i).bind (fun j => V (r ⟨i,j⟩)))).Reindex (U.bind V) where
  toFun x := ⟨r ⟨x.1,x.2.1⟩,x.2.2⟩
  tendsto' := by
    intro s h
    exact (eventually_bind W).mp (r.tendsto.eventually ((eventually_bind U).mp h))

end OAI.NumberTheory.Langlands.UFrame.Reindex
