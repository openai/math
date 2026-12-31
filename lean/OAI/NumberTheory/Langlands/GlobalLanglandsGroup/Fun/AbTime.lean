module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.CompactBasic

/-! Abelianization and time splitting (P6 fun:straight, except the last
clause on levels, for which see `Fun.AllStraight`). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

structure AbTime [HasPicard K] : Prop where
  ab : PicardAb K
  /-- Includes norm and transfer. -/
  laws : PicardLaws K
  finite_center {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsLie G] (f : K →ₜ* G) : Function.Surjective f → Finite (Subgroup.center G)
  splitting : ∃! s : Multiplicative ℝ →ₜ* TimeGroup K,
    ∀ t, (s t).1 = t ∧ s t ∈ Subgroup.center (TimeGroup K)
  unique (s : Multiplicative ℝ →* TimeGroup K)
    (ht : ∀ t, (s t).1 = t)
    (hc : ∀ t, s t ∈ Subgroup.center (TimeGroup K)) (t : Multiplicative ℝ) :
    s t = (t, 1)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
