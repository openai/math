module

public import OAI.NumberTheory.Langlands.CommonDefs
public import OAI.NumberTheory.Langlands.TraceSpectra
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.MapWeil
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.RootsBase

/-!
# WD fields to spectra fields
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WDFields

open FRep

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {ι : AlgClosure ℚ →+* k}
  {E D : IntermediateField ℚ (AlgClosure ℚ)}

variable {X : WD k W}

lemma matched {l : Type} [Field l] [CharZero l] {j : AlgClosure ℚ →+* l}
    {Y : WD l W} (h : SameWD ι j X Y) (g : W) :
    SameRoots ι j (X.r.roots g) (Y.r.roots g) := by
  obtain ⟨M, hx, hy⟩ := h
  exact ⟨M.r.roots g, (M.r.roots_map ι g).symm.trans (congrFun hx.r.roots g),
    (M.r.roots_map j g).symm.trans (congrFun hy.r.roots g)⟩

lemma roots (h : RationalWD ι E X) (g : W) :
    RootsOver ι E (X.r.roots g) := by
  intro j hj
  obtain ⟨σ, rfl⟩ := exists_gal_emb ι j
  exact matched (rationalWD_iff.mp h
    { σ with commutes' := fun x => ι.injective (hj x x.property) }) g

lemma char [IsAlgClosed k] (h : RationalWD ι E X) (g : W) :
    ∃ x ∈ E, X.r.char g = ι x := by
  have hr := roots h g
  rw [← sum_roots]
  obtain ⟨x, hx, -⟩ := hr.self.sum
  refine ⟨x, mem_of_fixed_emb ι ?_, hx⟩
  intro j hj
  obtain ⟨y, hy, hy'⟩ := (hr j hj).sum
  rw [ι.injective (hx.symm.trans hy), ← hy', ← hy]

lemma enlarge_model (le : E ≤ D) {M : WD E W}
    (h : (M.map (ι.comp (algebraMap E (AlgClosure ℚ)))).Iso X) :
    ((M.map (IntermediateField.inclusion le).toRingHom).map
      (ι.comp (algebraMap D (AlgClosure ℚ)))).Iso X :=
  (M.map_map ..).trans h

lemma enlarge (le : E ≤ D) (h : DefinedWD ι E X) : DefinedWD ι D X := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, enlarge_model le h⟩
