module

public import OAI.NumberTheory.Langlands.RawPP.Closed.RankClosure
public import OAI.NumberTheory.Langlands.FreeBasic
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.RawPP.Hom.DenseExtension

/-!
The metric analogue of a free system: closure of the core. Any
rank-scaling base change to a complete target extends to such a system.
-/

public section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} {S T : RankPP C}

@[expose] def DenseCore (S : RankPP C) : Prop :=
  ∀ ⦃X⦄ (p : S.pred X), p ∈ closure {q | S.Presented q}


theorem mem_core_closure_iff {X} (p : S.pred X) :
    p ∈ closure {q | S.Presented q} ↔
      ∀ ε > 0, ∃ (Y Z : C) (f : Mor X Y) (g : Mor Z Y), dist (S.ppair f g) p < ε := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨_, ⟨Y, Z, f, g, rfl⟩, h⟩ := h ε he
    exact ⟨Y, Z, f, g, (dist_comm ..).trans_lt h⟩
  · intro h ε he
    obtain ⟨Y, Z, f, g, h⟩ := h ε he
    exact ⟨_, ⟨Y, Z, f, g, rfl⟩, (dist_comm ..).trans_lt h⟩

/-- To approximate, can pass along an isometric embedding. -/
theorem denseCore_of_emb (i : S.Hom T)
    (hi : ∀ ⦃X⦄ (p q : S.pred X), dist (i p) (i q) = dist p q)
    (h : ∀ ⦃X⦄ (p : S.pred X), i p ∈ closure {q | T.Presented q}) :
    S.DenseCore := by
  intro X p
  rw [mem_core_closure_iff]
  intro ε he
  obtain ⟨Y, Z, f, g, d⟩ := (mem_core_closure_iff _).mp (h p) ε he
  exact ⟨Y, Z, f, g, by rwa [← hi, i.app_ppair]⟩

theorem closure_denseCore (S : RankPP C) :
    S.coreClosed.rankClosure.rankPP.DenseCore := by
  let U := S.coreClosed
  refine denseCore_of_emb U.rankClosure.rankIncl (fun _ p q => U.rankClosure.dist_rankIncl p q) ?_
  intro X
  rintro ⟨p, h⟩
  exact (U.mem_rankClosure p).mp h

theorem DenseCore.exists_hom_of_rank [T.Complete]
    (h : S.DenseCore) {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ ⦃X Y⦄ (f : Mor X Y), T.len.rank f = r * S.len.rank f) :
    ∃ g : S.Hom T, ∀ ⦃X⦄ (p : S.pred X), T.len (g p) = r * S.len p := by
  let U := S.coreClosed
  have hd X : DenseRange (U.rankIncl.app (X := X)) :=
    (U.denseRange_rankIncl_iff X).mpr (fun p => (U.mem_rankClosure p).mpr (h p))
  obtain ⟨f, hf⟩ := U.rankPP.len.exists_hom_of_rank_mul T.len T.strict S.corePP_free r
    (fun a => ht a)
  obtain ⟨g, hg, -⟩ := RawPP.Hom.extend_dense (i := U.rankIncl) (by intros; rfl) hd
    (f := f) hr (@hf)
  exact ⟨g, hg⟩

end OAI.NumberTheory.Langlands.RankPP
