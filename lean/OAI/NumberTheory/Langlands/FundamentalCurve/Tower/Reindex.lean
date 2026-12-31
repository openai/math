module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild

/-!
# Changing the indexing of the limit

Used to compare cofinite and cosparse levels, cf. Paper 6 `pres:cofinal`,
as well as straight levels. Any family containing all the distinguished Lie
stages is equally good: directed, same limit and same union of cuts. Indeed
every level is skew-transition isomorphic to its distinguished representative.

If every Lie quotient has finite center then all transitions here are plain
(see `straight_of_finite_centers`). Moreover our "cosparse" transition
criterion between cofinite levels is then equivalent to either the cofinite
or the at-all-common criterion with plain transitions
(see `Transition.alpha_eq`; converse is tautological).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Topology TimeGroup

variable {B : Base} (T : Tower B) [T.Valid]

def stageObj (q : LieQuotient T.K) : LevelObject B.P :=
  .of _ (T.isLevel q)

theorem le_stage (j : LevelObject B.P) : j ≤ T.stageObj (T.index j.m) := by
  obtain ⟨_, _, -, h, -⟩ := T.skew_iso j.level
  exact ⟨_, h⟩

variable {T} {I : Type*} (f : I → LevelObject B.P)

theorem stage_cofinal (h : ∀ q, T.stageObj q ∈ Set.range f)
    (j : LevelObject B.P) : ∃ i, j ≤ f i := by
  obtain ⟨i, hi⟩ := h (T.index j.m)
  exact ⟨i, hi.symm ▸ T.le_stage j⟩


/-- The cofinal family gives a directed diagram with the same
topological group limit. Indices need not be bundled with a preorder. -/
theorem limit_cofinal [LieQuotientSeparationAPI] (T : Tower B) [T.Valid]
    (h : ∀ j, ∃ i, j ≤ f i) :
    Directed (· ≤ ·) f ∧
    IsClosedEmbedding (fun z i => T.proj (f i).m z) ∧
    ∀ x : ∀ i, (f i).Z,
      (∀ ⦃i k⦄ (e : f i ≤ f k), LevelObject.arrow e (x k) = x i) →
      ∃! z, ∀ i, T.proj (f i).m z = x i := by
  choose g hg using h
  have := T.directed_level
  have hd : Directed (· ≤ ·) f := by
    intro i k
    obtain ⟨j, hj, hj'⟩ := exists_ge_ge (f i) (f k)
    exact ⟨g j, hj.trans (hg _), hj'.trans (hg _)⟩
  let c : (∀ i, (f i).Z) → ∀ j : LevelObject B.P, j.Z :=
    fun x j => LevelObject.arrow (hg j) (x _)
  have hc : Continuous c :=
    continuous_pi fun _ => (map_continuous _).comp (continuous_apply _)
  let p := fun z i => T.proj (f i).m z
  have hp : Continuous p := continuous_pi fun _ => map_continuous _
  have hcp : IsClosedEmbedding (c ∘ p) := by
    have : c ∘ p = fun z j => T.proj j.m z :=
      funext fun z => funext fun j => DFunLike.congr_fun (T.cone.compat (hg j)) z
    rw [this]
    exact T.limit.1
  have he : IsClosedEmbedding p := .of_continuous_injective_isClosedMap hp
    (Function.Injective.of_comp hcp.injective)
    (isProperMap_of_comp_of_t2 hp hc hcp.isProperMap).isClosedMap
  refine ⟨hd, he, fun x hx => ?_⟩
  have ha (j) (i : I) (hji : f (g j) ≤ f i) :
      LevelObject.arrow ((hg j).trans hji) (x i) = c x j := by
    rw [LevelObject.arrow_trans _ hji]
    exact congrArg (LevelObject.arrow (hg j)) (hx hji)
  have hcomp : ∀ ⦃j k⦄ (e : j ≤ k), LevelObject.arrow e (c x k) = c x j := by
    intro j k e
    obtain ⟨i, hji, hki⟩ := hd (g j) (g k)
    rw [← ha j i hji, ← ha k i hki]
    exact DFunLike.congr_fun (LevelObject.arrow_trans e ((hg k).trans hki)).symm (x i)
  obtain ⟨z, hz, -⟩ := T.limit.2 (c x) hcomp
  have hz' : p z = x := funext fun i => (hz (f i)).trans (hx (hg (f i)))
  exact ⟨z, congrFun hz', fun w hw => he.injective ((funext hw).trans hz'.symm)⟩

theorem cofinite_cofinal (T : Tower B) [T.Valid] :
    ∀ j, ∃ i : {j : LevelObject B.P // j.m.retained ∈ Filter.cofinite}, j ≤ i.val :=
  stage_cofinal _ (T := T) fun q => ⟨⟨_, T.retained_cofinite q⟩, rfl⟩

variable [B.Valid] [B.R.NeutralTensor] [TransitionAPI]

theorem cuts_cofinal (h : ∀ j, ∃ i, j ≤ f i) {X} (p : B.R.wires.pred X) :
    (∃ i, (f i).m.D.sub.mem p) ↔ ∃ j : LevelObject B.P, j.m.D.sub.mem p := by
  refine ⟨fun ⟨_, hp⟩ => ⟨_, hp⟩, ?_⟩
  rintro ⟨j, hp⟩
  obtain ⟨i, hi⟩ := h j
  obtain ⟨_, hu⟩ := LevelObject.le_iff.mp hi
  exact ⟨i, (hu.quotient (f i).level j.level).sub_le hp⟩

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

theorem cuts_index (T : Tower B) [T.Valid] (hm : m.IsLevel) :
    (T.motion (T.index m)).D.sub = m.D.sub := by
  obtain ⟨_, _, hf, hg, -⟩ := T.skew_iso hm
  exact le_antisymm (hf.quotient hm (T.isLevel _)).sub_le (hg.quotient (T.isLevel _) hm).sub_le


/-- A cofinite model on precisely the same group; common-prime displacements
agree everywhere by `Transition.alpha_eq`. -/
theorem cofinite_copy [SkewQuotientAPI] (hm : m.IsLevel) :
    ∃ n : PrimeMotion B.P G, n.IsLevel ∧ n.retained ∈ Filter.cofinite ∧
      n.D = m.D ∧ m.Transition n (.id _) ∧ n.Transition m (.id _) := by
  obtain ⟨n, hn, ht, hc⟩ := hm.quotient TimePreserving.id Function.surjective_id
  have e := (ht.quotient hm hn).eq_comp_of_injective Function.injective_id
  exact ⟨n, hn, hc, e.symm, ht, (hn.transition_iff hm).mpr ⟨.id, le_of_eq e⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
