module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Wave
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

open Filter
open scoped Topology

variable {R L M : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [TopologicalSpace R] [TopologicalSpace L]

/-- Condition on the support of any waves we're sensing. -/
structure Sense (S : Submodule R M) : Prop where
  smooth : ∀ x ∈ S, ∀ r : R, ∀ᶠ s in 𝓝 r, s • x = r • x
  fg : Module.Finite R (End R S)

variable [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] {S : Submodule R M}

lemma Sense.small (hS : Sense S) (l : End R S →ₗ[R] L) {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset S, ∀ f : End R S, (∀ v ∈ xs, f v = 0) → l f ∈ U := by
  have := hS.fg
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := End R S)
  obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.mp hU
  let w (a : Fin n → R) := ∑ i, a i • b i
  have lc : Continuous (fun a => l (w a)) := by
    simp only [w, map_sum, map_smul]
    fun_prop
  let hit (v : S) := {a | w a v ≠ 0}
  have ho (v : S) : IsOpen (hit v) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    have h : ∀ᶠ d in 𝓝 a, ∀ i, d i • b i v = a i • b i v := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [((continuous_apply i).tendsto a).eventually (hS.smooth (b i v) (b i v).property (a i))] with _ hr
      exact Subtype.ext hr
    filter_upwards [h] with d hd
    have : w d v = w a v := by simp [w, hd]
    exact show w d v ≠ 0 by rw [this]; exact ha

  have hc : IsCompact {a | l (w a) ∉ V} := (hV.preimage lc).isClosed_compl.isCompact
  have hcover : {a | l (w a) ∉ V} ⊆ ⋃ v : S, hit v := by
    intro a ha
    by_contra! ht
    have : w a = 0 := by
      ext v : 1
      by_contra he
      exact ht (Set.mem_iUnion.mpr ⟨v, he⟩)
    exact ha (by rw [this, map_zero]; exact hV0)
  obtain ⟨xs, hx⟩ := hc.elim_finite_subcover hit ho hcover
  refine ⟨xs, fun f hf => hVU ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, w a = f :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hb ▸ Submodule.mem_top)
  by_contra ha
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (@hx a ha)
  obtain ⟨hv, hv'⟩ := Set.mem_iUnion.mp hv
  exact hv' (hf v hv)

attribute [local instance] Wave.deck Wave.tower Wave.deck_comm Wave.deck_comm'

/-- Endomorphism orbit of a wave in finite level. -/
def strokes (x : Wave R L M) (hx : x ∈ Wave.over L S) :
    End R S →ₗ[R] Wave R L M where
  toFun f := Wave.send L S.subtype (Wave.act L f (Wave.restr x hx))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace R] [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L]
  [ContinuousAdd L] in
lemma strokes_apply (x : Wave R L M) (hx : x ∈ Wave.over L S) (f : End R M)
    (hf : ∀ v ∈ S, f v ∈ S) :
    strokes x hx (f.restrict hf) = Wave.act L f x := rfl

lemma Sense.listen (hS : Sense S) {x : Wave R L M} (hx : x ∈ Wave.over L S)
    (l : Wave R L M →ₗ[L] L) {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset M, (∀ v ∈ xs, v ∈ S) ∧
      ∀ f : End R M, (∀ v ∈ S, f v ∈ S) →
        (∀ v ∈ xs, f v = 0) → l (Wave.act L f x) ∈ U := by
  classical
  obtain ⟨xs, hx'⟩ := hS.small ((l.restrictScalars R).comp (strokes x hx)) hU
  refine ⟨xs.image Subtype.val, ?_, fun f hf h => hx' (f.restrict hf)
    (fun _ hv => Subtype.ext (h _ (Finset.mem_image_of_mem _ hv)))⟩
  intro v hv
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv
  exact v.property

lemma Sense.listen_eigen (hS : Sense S) {x : Wave R L M}
    (hx : x ∈ Wave.over L S) (hne : x ≠ 0)
    {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset M, (∀ v ∈ xs, v ∈ S) ∧
      ∀ (f : End R M) (a : L), (∀ v ∈ S, f v ∈ S) →
        (∀ v ∈ xs, f v = 0) → Wave.act L f x = a • x → a ∈ U := by
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one L hne
  obtain ⟨xs, hxs, hb⟩ := hS.listen hx l hU
  refine ⟨xs, hxs, fun f a hf hz he => ?_⟩
  have := hb f hf hz
  rwa [he, map_smul, hl, smul_eq_mul, mul_one] at this

/-- Approximating an operator mandates characteristic-zero span containment. -/
lemma Sense.closure [T1Space L] (hS : Sense S) {x : Wave R L M}
    (hx : x ∈ Wave.over L S) {f : End R M} (hf : ∀ v ∈ S, f v ∈ S)
    {P : Submodule L (Wave R L M)}
    (h : ∀ xs : Finset M, (∀ v ∈ xs, v ∈ S) →
      ∃ g : End R M, (∀ v ∈ S, g v ∈ S) ∧
        (∀ v ∈ xs, g v = f v) ∧ Wave.act L g x ∈ P) :
    Wave.act L f x ∈ P := by
  by_contra hn
  obtain ⟨l, hn, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨xs, hxs, hb⟩ := hS.listen hx l (compl_singleton_mem_nhds hn.symm)
  obtain ⟨g, hg, hfg, he⟩ := h xs hxs
  apply hb (f - g) (fun _ hv => S.sub_mem (hf _ hv) (hg _ hv))
    (fun _ hv => sub_eq_zero.mpr (hfg _ hv).symm)
  have hm := Submodule.mem_map_of_mem (f := l) he
  rw [hl, Submodule.mem_bot] at hm
  rw [map_sub, LinearMap.sub_apply, map_sub, hm, sub_zero]; rfl

omit [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] in
lemma Sense.finite_orbit (hS : Sense S) {x : Wave R L M} (hx : x ∈ Wave.over L S) :
    ∃ P : Submodule L (Wave R L M), Module.Finite L P ∧ x ∈ P ∧ P ≤ Wave.over L S ∧
      ∀ f : End R M, (∀ v ∈ S, f v ∈ S) → ∀ y ∈ P, Wave.act L f y ∈ P := by
  have := hS.fg
  let Q := LinearMap.range (strokes x hx)
  have hQ : Q.FG := Module.Finite.iff_fg.mp inferInstance
  refine ⟨Submodule.span L ↑Q, Module.Finite.iff_fg.mpr hQ.span,
    Submodule.subset_span (show x ∈ Q from ⟨1, rfl⟩), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩ b
    exact (f _).property
  · intro f hf
    have : Submodule.span L ↑Q ≤ (Submodule.span L ↑Q).comap (Wave.act L f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span (s := (Q : Set (Wave R L M)))
        ⟨f.restrict hf * g, rfl⟩
    exact fun _ hy => this hy
