module

public import OAI.NumberTheory.Langlands.GradeAccess
import OAI.Combinatorics.Langlands.RankUltra

/-!
# Use the ordinary cut ultralimit on the input side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open Combinatorics.Langlands

variable {I : Type} {L : I → Type} {M : Type*}
  [CompleteLattice M] [Ranked M]
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

/-- A valid access always factors, via the ordinary ultralimit and
a monotone rank-preserving map. -/
structure Entry (g : GradeAccess L M) (U : UFrame I) (c : I → ℝ) where
  Mid : Type
  [midLat : CompleteLattice Mid]
  [midRank : Ranked Mid]
  [midOK : CutOK Mid]
  lim : RankLimit U L c Mid
  into : RankMono Mid g.Raw
  scale : into.scale = 1
  through (x : ∀ i, L i) : into (lim x) = g.gut x

attribute [instance] Entry.midLat Entry.midRank Entry.midOK

variable {g : GradeAccess L M} {U : UFrame I} {n : I → ℕ}
  {f : ∀ i, RankStair (n i) (L i)} {c : I → ℝ}
  (h : g.Valid U f c)

include h

theorem Valid.entry : Nonempty (g.Entry U c) := by
  obtain ⟨G, _, _⟩ := h.grader
  have : RankUltraBound U L c := by
    obtain ⟨b, hb⟩ := exists_gt (rk (g.gut ⊤))
    exact .of_top G.lim.nonneg ⟨b, (h.tendsto_rk _).eventually (ge_mem_nhds hb)⟩
  let R := RankUltra.lim U L c
  have hmono (x y) (hxy : R x ≤ R y) : g.gut x ≤ g.gut y := by
    apply gap_nonpos.mp
    exact h.gap_le fun s hs => (R.le_iff.mp hxy).eventually (ge_mem_nhds hs)
  choose r hr using RankUltra.lim_surjective U L c
  change ∀ z, R (r z) = z at hr
  have he (x) : g.gut (r (R x)) = g.gut x :=
    le_antisymm (hmono _ _ (hr _).le) (hmono _ _ (hr _).ge)
  let f : RankMono (RankUltra U L c) g.Raw := {
    toFun := fun z => g.gut (r z)
    monotone := fun x y hxy => hmono _ _ (by rwa [hr, hr])
    map_top := by rw [← map_top R, he, h.gut_top]
    map_bot := by rw [← map_bot R, he, h.gut_bot]
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply z := by
      rw [one_mul]
      simpa [hr] using tendsto_nhds_unique (h.tendsto_rk (r z)) (R.tendsto_rk (r z))
  }
  exact ⟨⟨_, R, f, rfl, he⟩⟩

end OAI.NumberTheory.Langlands.GradeAccess
