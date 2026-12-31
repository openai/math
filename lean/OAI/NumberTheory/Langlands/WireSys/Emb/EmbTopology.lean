module

public import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# The pointwise topology on embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace Emb

variable {C : Ac} [Tensor C] {S T U : WireSys C} {X : C} {ι : Type*}

/-- Family of evaluation functions. -/
def evalFamily (f : S.Emb T) (X : C) (p : S.pred X) : T.pred X := f p

instance : TopologicalSpace (S.Emb T) :=
  TopologicalSpace.induced evalFamily inferInstance

theorem isEmbedding_evalFamily : IsEmbedding (evalFamily (S := S) (T := T)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (fun {X} p => congrFun (congrFun h X) p)⟩

instance : T2Space (S.Emb T) := isEmbedding_evalFamily.t2Space

theorem tendsto_iff {l : Filter ι} {f : ι → S.Emb T} {g : S.Emb T} :
    Tendsto f l (𝓝 g) ↔ ∀ ⦃X⦄ (p : S.pred X), Tendsto (fun i => f i p) l (𝓝 (g p)) := by
  rw [isEmbedding_evalFamily.tendsto_nhds_iff]
  simp only [tendsto_pi_nhds]
  rfl

theorem tendsto_apply {l : Filter ι} {f : ι → S.Emb T} {g : S.Emb T}
    {p : ι → S.pred X} {q : S.pred X}
    (hf : Tendsto f l (𝓝 g)) (hp : Tendsto p l (𝓝 q)) :
    Tendsto (fun i => f i (p i)) l (𝓝 (g q)) := by
  have h := tendsto_iff.mp hf q
  have d : Tendsto (fun i => dist (f i q) (f i (p i))) l (𝓝 0) := by
    simpa [dist_app] using tendsto_const_nhds (x := q) |>.dist hp
  exact h.congr_dist d

theorem tendsto_comp {l : Filter ι}
    {f : ι → S.Emb T} {g : S.Emb T} {f' : ι → T.Emb U} {g' : T.Emb U}
    (hf' : Tendsto f' l (𝓝 g')) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => (f' i).comp (f i)) l (𝓝 (g'.comp g)) :=
  tendsto_iff.mpr fun _ p => by
    simp only [comp_app]
    exact tendsto_apply hf' (tendsto_iff.mp hf p)

variable [TopologicalSpace ι]

theorem continuous_iff {f : ι → S.Emb T} :
    Continuous f ↔ ∀ ⦃X⦄ (p : S.pred X), Continuous fun i => f i p := by
  rw [isEmbedding_evalFamily.continuous_iff]
  simp only [continuous_pi_iff]
  rfl

theorem continuous_apply {f : ι → S.Emb T} {p : ι → S.pred X}
    (hf : Continuous f) (hp : Continuous p) :
    Continuous fun i => f i (p i) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_apply hf.continuousAt hp.continuousAt

theorem continuous_comp {f : ι → S.Emb T} {g : ι → T.Emb U}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous fun i => (g i).comp (f i) :=
  continuous_iff.mpr fun _ p => by
    simp only [comp_app]
    exact continuous_apply hg (continuous_iff.mp hf p)

end Emb
end OAI.NumberTheory.Langlands.WireSys
