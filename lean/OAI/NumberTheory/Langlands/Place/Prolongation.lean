module

public import OAI.NumberTheory.Langlands.ClosureHom.Abs
public import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Prolongations of places

A prolongation of a place `v` can be given by an absolute value extending
`v.abv`. Each is represented by a localization into the algebraic closure
of the completion. For prolongation stabilizers see
`ClosureHom.mem_range_galMap_iff_norm`.
-/

public section

namespace OAI.NumberTheory.Langlands.Place
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (v : Place K)

/-- Recognize an absolute value extending a normalized one as that of a place. -/
lemma exists_of_abv (f : K →+* L) (a : AbsoluteValue L ℝ)
    (h : ∀ x, a (f x) = v.abv x) :
    ∃ w : Place L, w.abv = a ∧ w.restrict f = v := by
  let := f.toAlgebra
  obtain ⟨l, _, hl⟩ := ClosureHom.realize_abs (algebraMap K v.Comp) v.denseRange a
    (fun x => (h x).trans (v.norm_algebraMap _).symm)
  obtain ⟨w, g, hg, he⟩ := Langlands.exists_extend_bar l
  have ha : w.abv = a := by
    ext x
    rw [← w.norm_algebraMap, ← hl, ← he,
      hg.norm_map_of_map_zero (map_zero _)]
  refine ⟨w, ha, ext (fun x => ?_)⟩
  rw [abv_restrict, ha, h]

lemma exists_loc (a : AbsoluteValue (AlgClosure K) ℝ)
    (h : ∀ x, a (algebraMap K _ x) = v.abv x) :
    ∃ l : ClosureHom K v.Comp,
      l.base = algebraMap K _ ∧ ∀ x, ‖l.bar x‖ = a x :=
  ClosureHom.exists_of_absoluteValue _ v.denseRange _
    (fun x => (h x).trans (v.norm_algebraMap _).symm)

/-- Transitivity on prolongations. -/
lemma exists_gal_abv (a b : AbsoluteValue (AlgClosure K) ℝ)
    (ha : ∀ x, a (algebraMap K _ x) = v.abv x)
    (hb : ∀ x, b (algebraMap K _ x) = v.abv x) :
    ∃ σ : AbsGal K, ∀ x, b (σ x) = a x := by
  obtain ⟨f, hf, hf'⟩ := v.exists_loc _ ha
  obtain ⟨g, hg, hg'⟩ := v.exists_loc _ hb
  obtain ⟨σ, hσ⟩ := g.exists_auto f (hg.trans hf.symm)
  exact ⟨σ, fun x => by rw [← hf', ← hg', ← hσ]; rfl⟩

lemma denseRange_loc : DenseRange v.loc.base := v.denseRange

lemma galMap_loc_injective : Function.Injective v.loc.galMap :=
  v.loc.galMap_injective_of_denseRange v.denseRange_loc

end OAI.NumberTheory.Langlands.Place
