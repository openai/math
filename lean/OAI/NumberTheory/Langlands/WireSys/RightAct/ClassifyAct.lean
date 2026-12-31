module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActDeck
public import OAI.NumberTheory.Langlands.WireSys.Emb.Classify

/-!
# Classification via compact actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {K G : Type}
  [Group K] (a : T.RightAct K)

theorem hasLabel_fix_univ [MeasurableSpace G] {X : C} (u : T.Label X G) :
    (a.fix Set.univ).HasLabel u ↔ ∀ k, (a.act k).label u = u :=
  ⟨fun h k => Meter.ext fun D _ => h D k trivial,
    fun h D k _ => congrArg (Meter.cell · D) (h k)⟩

theorem classifies [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [S.Complete] [T.Complete] [T.Independent]
    (i : S.Emb T) (hrange : i.range = (a.fix Set.univ))
    (ha : a.IsContinuous)
    (hs : ∀ {X : C} {p : S.Label (X ⊗ₒ X) G}, S.IsCocycle X p → T.CanSplit X (i.label p))
    (hr : ∀ φ : K →ₜ* G, ∃ (X : C) (u : T.Label X G), 0 < T.mass X ∧ a.HasDeck u φ) :
    i.Classifies (a.HasDeck (G := G)) where
  splits h := hs h
  total {X u} h := by
    refine a.exists_hasDeck ha u h.pos ?_
    rw [← hasLabel_fix_univ, ← hrange, Emb.hasLabel_range]
    exact (Emb.hasProfile_iff.mp h).2
  realizes φ := by
    obtain ⟨X, u, h, d⟩ := hr φ
    refine ⟨X, u, Emb.hasProfile_iff.mpr ⟨h, ?_⟩, d⟩
    rw [← Emb.hasLabel_range, hrange, hasLabel_fix_univ]
    exact d.edge
  mixed hu hv du dv g := by
    rw [← Emb.hasLabel_range, hrange, hasLabel_fix_univ]
    exact forall_congr' (du.cross_fixed_iff dv hu.pos hv.pos g)

end OAI.NumberTheory.Langlands.WireSys.RightAct
