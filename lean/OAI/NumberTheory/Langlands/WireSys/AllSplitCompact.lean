module

public import OAI.NumberTheory.Langlands.WireSys.Compact
import OAI.NumberTheory.Langlands.WireSys.SplitCompactPi
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Splitting at compact metrizable targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable [S.Complete] [S.Independent] {p : S.Label (X ⊗ₒ X) G}

theorem canSplit_of_lie
    (hX : 0 < S.mass X)
    (h : ∀ (L : Type) [Group L] [TopologicalSpace L] [IsCompactLie L]
      [MeasurableSpace L] [BorelSpace L] (f : G →ₜ* L),
      S.CanSplit X (p.map f f.continuous.measurable)) :
    S.CanSplit X p := by
  obtain ⟨q,-,cof⟩ := LieQuotient.exists_cofinal (K := G)
  apply canSplit_of_pi hX h (fun i => (q i).proj)
  intro x y he
  by_contra ne
  obtain ⟨r,hr⟩ := LieQuotient.separates ne
  obtain ⟨i,hi⟩ := cof r
  apply hr
  rw [← LieQuotient.projOfLE_proj hi x, ← LieQuotient.projOfLE_proj hi y, he]

theorem AllSplit.split_compact (h : S.AllSplit) (hp : S.IsCocycle X p) :
    S.CanSplit X p :=
  canSplit_of_lie hp.pos (fun _ _ _ _ _ _ _ => h _ _ _ (hp.map _ _))

end OAI.NumberTheory.Langlands.WireSys
