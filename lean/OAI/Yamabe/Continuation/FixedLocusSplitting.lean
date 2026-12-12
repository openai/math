module

public import OAI.Yamabe.Continuation.CompactnessGrid
public import OAI.Yamabe.Continuation.LiftingProblem
public import OAI.Yamabe.Continuation.FixedStratum
import OAI.Yamabe.Continuation.LayerComparison

/-!
Splitting the fixed loci into layers makes it possible to apply the trace comparison to the
monopole count.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Continuation.DegreeComparison
open Topology Filter TopologicalSpace PerturbedEquations Yamabe.Cohomology.AlexanderSpanier

variable {I : Type}

/-! ## CompactFamily of a stack -/

def compactLayerFamily (S : LayerFamily I) (s : ParameterStage I) :
    CompactFamily ℕ s.parameters S.W where
  X k := (S.layer k).Configuration
  observation := S.observations
  accepts k p := (S.layer k).Solution s p

open LayerFamily in
/-- Niceness follows from soundness: ultrafilter extraction gives
properness and upper semicontinuity of layer number. -/
theorem properFamily {S : LayerFamily I} [MetrizableSpace S.W] {s : ParameterStage I}
    (h : (compactLayerFamily S s).Compactness id) : S.ProperFamily s := by
  have emb : IsEmbedding (fun z : S.SolutionSpace s => (z.p, S.observations z.k z.x)) := by
    refine ⟨⟨rfl⟩, ?_⟩
    rintro ⟨p, i, x, hx⟩ ⟨q, j, y, hy⟩ he
    obtain ⟨rfl, hobs⟩ : p = q ∧ S.observations i x = S.observations j y := Prod.mk.inj he
    have : i = j := h.separates hx hy hobs
    subst j
    have : x = y := h.inj hx hy hobs
    subst y
    rfl
  have := emb.metrizableSpace
  have hp : Continuous (SolutionSpace.p : S.SolutionSpace s → s.parameters) := emb.continuous.fst
  have extract (u : Ultrafilter (S.SolutionSpace s)) (p : s.parameters) (ht : Tendsto (SolutionSpace.p : S.SolutionSpace s → s.parameters) u (𝓝 p)) :
      ∃ z : S.SolutionSpace s, z.p = p ∧ Tendsto id u (𝓝 z) ∧ ∀ᶠ y : S.SolutionSpace s in u, y.k ≤ z.k := by
    obtain ⟨k, x, hx, ht', hk⟩ := h.extract u SolutionSpace.k SolutionSpace.p p SolutionSpace.x SolutionSpace.isSol ht
    exact ⟨⟨p, k, x, hx⟩, rfl, emb.tendsto_nhds_iff.mpr (ht.prodMk_nhds ht'), hk⟩
  exact {
    metrizable := inferInstance
    proper := by
      refine isProperMap_iff_ultrafilter.mpr ⟨hp, ?_⟩
      intro u p ht
      obtain ⟨z, e, t, -⟩ := extract u p ht
      exact ⟨z, e, tendsto_id'.mp t⟩
    upper := by
      intro k
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      apply mem_iff_ultrafilter.mpr
      intro u hu
      obtain ⟨y, -, t, hy⟩ := extract u z.p ((hp.tendsto z).mono_left hu)
      have : y = z := tendsto_nhds_unique t (tendsto_id'.mpr hu)
      subst y
      exact hy.mono fun x hx => hx.trans hz
    embedding k := emb.of_comp_iff.mp (h.embedding k)
  }

/-! ## Splitting each layer -/

/-- Solution in unrestricted quotient. -/
@[expose]
def IsSolutionOrbit (l : EquationLayer I) (s : ParameterStage I) (p : s.parameters)
    (q : l.a.OrbitSpace) : Prop :=
  ∃ x, l.a.orbitProjection x = q ∧ l.eval s p x = 0

private def selectLayer {l : EquationLayer I} {T : Set l.X} (d : FixedStratum l T) :
    Bool → EquationLayer I
  | false => l
  | true => d.layer

section
variable {l : EquationLayer I} {T : Set l.X} (d : FixedStratum l T)

private def toSampleDomain : (b : Bool) → (selectLayer d b).Configuration → l.a.OrbitSpace
  | false => Subtype.val
  | true => d.map

private theorem toHost_embedding (b : Bool) : IsEmbedding (toSampleDomain d b) := by
  cases b
  · exact IsEmbedding.subtypeVal
  · exact d.embedding

private theorem toHost_accepts (s : ParameterStage I) {p : s.parameters} {b : Bool}
    {v : (selectLayer d b).Configuration} (hv : (selectLayer d b).Solution s p v) :
    IsSolutionOrbit l s p (toSampleDomain d b v) := by
  cases b
  · obtain ⟨x, -, hx, hx'⟩ := hv
    exact ⟨x, hx, hx'⟩
  · exact (d.solution s p v).mp hv

private theorem toHost_mem (hl : l.RegularEquation) (b : Bool) (v : (selectLayer d b).Configuration) :
    toSampleDomain d b v ∈ l.a.orbitProjection '' l.U ↔ b = false := by
  cases b
  · exact iff_of_true v.property rfl
  apply iff_of_false _ (by decide)
  obtain ⟨x, ⟨-, hx⟩, ex⟩ : toSampleDomain d true v ∈ l.a.orbitProjection '' (T \ l.U) := by
    rw [← d.image]
    exact ⟨v, rfl⟩
  rintro ⟨y, hy, ey⟩
  obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp (ey.trans ex.symm)
  exact hx (hl.stable g hy)

private theorem toHost_cover {s : ParameterStage I} {p : s.parameters} {q : l.a.OrbitSpace}
    (hq : IsSolutionOrbit l s p q) (tri : ∀ x, l.eval s p x = 0 → x ∈ T) :
    ∃ b v, (selectLayer d b).Solution s p v ∧ toSampleDomain d b v = q := by
  obtain ⟨x, rfl, hx⟩ := hq
  by_cases hu : x ∈ l.U
  · exact ⟨false, ⟨_, x, hu, rfl⟩, ⟨x, hu, rfl, hx⟩, rfl⟩
  obtain ⟨v, e⟩ : l.a.orbitProjection x ∈ Set.range d.map := by
    rw [d.image]
    exact ⟨x, ⟨tri x hx, hu⟩, rfl⟩
  exact ⟨true, v, (d.solution s p v).mpr ⟨x, e.symm, hx⟩, e⟩

theorem eval_base (l : EquationLayer I) (t : ℝ) (x : l.X) :
    l.eval (ParameterStage.base I) t x = l.f t x := by
  simp [EquationLayer.eval, ParameterStage.base]

private theorem root_control (hl : l.RegularEquation) (t : ℝ) (b : Bool)
    (h : (selectLayer d b).roots t ≠ ∅) :
    ∃ x, l.f t x = 0 ∧ (x ∈ l.U → b = false) := by
  obtain ⟨y, hy, ey⟩ := Set.nonempty_iff_ne_empty.mpr h
  let v : (selectLayer d b).Configuration := ⟨_, y, hy, rfl⟩
  have hv : (selectLayer d b).Solution (ParameterStage.base I) t v :=
    ⟨y, hy, rfl, (eval_base _ t y).trans ey⟩
  obtain ⟨x, ex, hx⟩ := toHost_accepts d _ hv
  exact ⟨x, (eval_base l t x).symm.trans hx,
    fun xu => (toHost_mem d hl b v).mp ⟨x, xu, ex⟩⟩

end

/-! ## Cohomology with two layers per cost -/

variable {W : Type}

@[expose]
def chargeFamily (L : NegativeCharge → EquationLayer I) (obs : ∀ k, (L k).a.OrbitSpace → W)
    (s : ParameterStage I) :
    CompactFamily NegativeCharge s.parameters W where
  X k := (L k).a.OrbitSpace
  observation := obs
  accepts k := IsSolutionOrbit (L k) s

private def tags : NegativeCharge × Bool ≃ ℕ :=
  Equiv.ofBijective _ (splitRank_bijective _ NegativeCharge.rank_bijective)

private theorem tags_top : tags.symm 0 = (NegativeCharge.top, false) := by
  apply tags.injective
  rw [tags.apply_symm_apply]
  simp [tags, CompactFamily.splitRank, NegativeCharge.rank_top]

variable [TopologicalSpace W]
variable {L : NegativeCharge → EquationLayer I} {T : ∀ k, Set (L k).X}
  (D : ∀ k, FixedStratum (L k) (T k))
  (obs : ∀ k, (L k).a.OrbitSpace → W)

private def splitLayerFamily : LayerFamily I where
  layer n := selectLayer (D (tags.symm n).1) (tags.symm n).2
  W := W
  observations n q := obs _ (toSampleDomain (D (tags.symm n).1) (tags.symm n).2 q)

variable [MetrizableSpace W]

private theorem splitNice (s : ParameterStage I)
    (good : ∀ k, (L k).RegularEquation)
    (tri : ∀ k p x, (L k).eval s p x = 0 → x ∈ T k)
    (sound : (chargeFamily L obs s).Compactness NegativeCharge.rank) :
    (splitLayerFamily D obs).ProperFamily s := by
  have : MetrizableSpace (splitLayerFamily D obs).W := inferInstanceAs (MetrizableSpace W)
  apply properFamily
  let G : CompactFamily (NegativeCharge × Bool) s.parameters W := {
    X j := (selectLayer (D j.1) j.2).Configuration
    observation j q := obs _ (toSampleDomain (D j.1) j.2 q)
    accepts j := (selectLayer (D j.1) j.2).Solution s
  }
  -- Split the sound grid, then reindex to get the grid of our stack.
  have hg : G.Compactness (CompactFamily.splitRank NegativeCharge.rank) :=
    sound.split G (fun j => toSampleDomain (D j.1) j.2)
      (fun j => toHost_embedding (D j.1) j.2)
      (fun _ _ => rfl)
      (fun {j} _ _ h => toHost_accepts (D j.1) s h)
      (fun k => (L k).a.orbitProjection '' (L k).U)
      (fun k => (L k).a.isOpenMap_q _ (good k).openU)
      (fun j => toHost_mem (D j.1) (good j.1) j.2)
      (fun {i p _} h => toHost_cover (D i) h (tri i p))
  exact hg.pull tags.symm tags.symm.bijective id (by
    intro j j' h
    change tags (tags.symm j) < tags (tags.symm j') at h
    simpa using h)

/-- Application of the middle theorem, given one ambient layer problem
per cost, the ambient compactness conditions, and partner existence. -/
theorem split_compare
    (L : NegativeCharge → EquationLayer I) (T : ∀ k, Set (L k).X)
    (obs : ∀ k, (L k).a.OrbitSpace → W)
    (good : ∀ k, (L k).RegularEquation)
    (tri : ∀ k (s : ParameterStage I) p x, (L k).eval s p x = 0 → x ∈ T k)
    (sound : ∀ s, (chargeFamily L obs s).Compactness NegativeCharge.rank)
    (acyclic : ∀ k, (cochainComplex (L k).Configuration).Vanishes (L k).index)
    (partner : ∀ k, Nonempty (FixedStratum (L k) (T k)))
    (index : (L NegativeCharge.top).d = 0)
    (start : ∀ k x, (L k).f 0 x = 0 → k = NegativeCharge.top ∧ x ∈ (L k).U)
    (finish : ∀ k x, (L k).f 1 x = 0 → k = NegativeCharge.top ∧ x ∈ (L k).U) :
    (L NegativeCharge.top).count 0 = (L NegativeCharge.top).count 1 := by
  let D := fun k => Classical.choice (partner k)
  let S := splitLayerFamily D obs
  have top : S.layer 0 = L NegativeCharge.top := by
    change selectLayer (D (tags.symm 0).1) (tags.symm 0).2 = L NegativeCharge.top
    rw [tags_top]
    rfl
  have lv (k : NegativeCharge) (b : Bool) : S.layer (tags (k, b)) = selectLayer (D k) b := by
    change selectLayer (D (tags.symm (tags (k, b))).1) (tags.symm (tags (k, b))).2 = _
    rw [tags.symm_apply_apply]
  have endpoint (t : ℝ) (ht : ∀ k x, (L k).f t x = 0 → k = NegativeCharge.top ∧ x ∈ (L k).U)
      (n : ℕ) (hn : n ≠ 0) : (S.layer n).roots t = ∅ := by
    obtain ⟨⟨k, b⟩, rfl⟩ := tags.surjective n
    rw [lv]
    by_contra h
    obtain ⟨x, hx, hb⟩ := root_control (D k) (good k) t b h
    obtain ⟨rfl, hxu⟩ := ht k x hx
    apply hn
    rw [hb hxu, ← tags_top, tags.apply_symm_apply]
  rw [← top]
  apply LayerFamily.Comparison.count_eq
  exact {
    regular_equations := by
      intro n
      obtain ⟨⟨k, b⟩, rfl⟩ := tags.surjective n
      rw [lv]
      cases b
      · exact good k
      · exact (D k).regular_equation
    properFamily s := splitNice D obs s good (fun k => tri k s) (sound s)
    index := by rw [top]; exact index
    -- For partners we don't need a cohomology hypothesis: negative dimension.
    acyclic := by
      intro n _
      obtain ⟨⟨k, b⟩, rfl⟩ := tags.surjective n
      rw [lv]
      cases b
      · exact fun _ => acyclic k
      · exact fun h => (not_le.mpr (D k).negative_index h).elim
    start := endpoint 0 start
    finish := endpoint 1 finish
  }

end Yamabe.Continuation.DegreeComparison

end

end

end OAI
