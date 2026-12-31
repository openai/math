module

public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter Topology
open scoped ENNReal

theorem UFrame.tendsto_compact_limUnder {I X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (U : UFrame I) (f : I → X) :
    Tendsto f U.f (𝓝 (limUnder U.f f)) :=
  (U.ultra.map f).le_nhds_lim

namespace RankUL.IsHeightUL

variable {C : Ac} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  {Q : RankPP.UL U S T} {h h' : ∀ i, (S i).Height} {k k' : T.Height} {X : C}

theorem le_limUnder (a : Q.IsHeightUL h k) (p : ∀ i, (S i).pred X) :
    k (Q.cls p) ≤ limUnder U.f (fun i => h i (p i)) :=
  a.le p (U.tendsto_compact_limUnder _)

theorem le_of_le (a : Q.IsHeightUL h k) (p : ∀ i, (S i).pred X)
    {c : I → ℝ≥0∞} {d} (hc : Tendsto c U.f (𝓝 d)) (hl : ∀ᶠ i in U.f, h i (p i) ≤ c i) :
    k (Q.cls p) ≤ d :=
  (a.le_limUnder p).trans (le_of_tendsto_of_tendsto (U.tendsto_compact_limUnder _) hc hl)

theorem mono (a : Q.IsHeightUL h k) (b : Q.IsHeightUL h' k')
    (hl : ∀ᶠ i in U.f, ∀ p : (S i).pred X, h i p ≤ h' i p) (p : T.pred X) :
    k p ≤ k' p := by
  obtain ⟨q,rfl,hq⟩ := b.recover p
  exact a.le_of_le q hq (hl.mono fun i hi => hi (q i))

theorem congr (a : Q.IsHeightUL h k) (b : Q.IsHeightUL h' k')
    (hl : ∀ᶠ i in U.f, h i = h' i) : k = k' := by
  ext X p
  exact le_antisymm
    (a.mono b (hl.mono fun i hi x => by rw [hi]) _)
    (b.mono a (hl.mono fun i hi x => by rw [hi]) _)

theorem unique (a : Q.IsHeightUL h k) (b : Q.IsHeightUL h k') : k = k' :=
  a.congr b (.of_forall fun _ => rfl)

end RankUL.IsHeightUL
end OAI.NumberTheory.Langlands
