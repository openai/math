module

public import OAI.NumberTheory.Langlands.VerticalLemmas
public import OAI.NumberTheory.Langlands.Conjugate

/-!
# Further vertical estimates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter Set
open scoped ComplexConjugate

lemma verticalEnd_union (s t : Set ℝ) :
    verticalEnd (s ∪ t) = verticalEnd s ⊔ verticalEnd t := by
  unfold verticalEnd
  rw [← inf_sup_right, sup_principal]; rfl

namespace Mer

variable {s t : Set ℝ} {k : ℤ} {f : Mer}

lemma VerticalBound.union (hs : f.VerticalBound s k) (ht : f.VerticalBound t k) :
    f.VerticalBound (s ∪ t) k := by
  unfold VerticalBound
  rw [verticalEnd_union, eventually_sup]
  exact ⟨hs, ht⟩

lemma IsVerticalPolyOn.union (hs : f.IsVerticalPolyOn s) (ht : f.IsVerticalPolyOn t) :
    f.IsVerticalPolyOn (s ∪ t) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  exact ⟨max k l, (hk.of_le (le_max_left ..)).union (hl.of_le (le_max_right ..))⟩

lemma IsVerticalRapidOn.union (hs : f.IsVerticalRapidOn s) (ht : f.IsVerticalRapidOn t) :
    f.IsVerticalRapidOn (s ∪ t) :=
  fun k => (hs k).union (ht k)

lemma VerticalBound.conjugate (h : f.VerticalBound s k) :
    (Mer.conjugate f).VerticalBound s k := by
  obtain ⟨T, hT⟩ := eventually_verticalEnd.mp h
  refine eventually_verticalEnd.mpr ⟨T, fun z hz htz => ?_⟩
  simpa using hT (conj z) hz (by simpa)

lemma IsVerticalPolyOn.conjugate (h : f.IsVerticalPolyOn s) :
    (Mer.conjugate f).IsVerticalPolyOn s :=
  h.imp (fun _ => VerticalBound.conjugate)

lemma IsVerticalPoly.conjugate (h : f.IsVerticalPoly) :
    (Mer.conjugate f).IsVerticalPoly :=
  fun a b => (h a b).conjugate

lemma IsVerticalRapidOn.conjugate (h : f.IsVerticalRapidOn s) :
    (Mer.conjugate f).IsVerticalRapidOn s :=
  fun k => (h k).conjugate

lemma IsVerticalRapid.conjugate (h : f.IsVerticalRapid) :
    (Mer.conjugate f).IsVerticalRapid :=
  fun a b => (h a b).conjugate

lemma isVerticalPolyOn_const (c : ℂ) : (const c).IsVerticalPolyOn s :=
  .of_bounded (C := ‖c‖) (.of_forall fun _ => le_rfl)

lemma isVerticalPolyOn_one : IsVerticalPolyOn 1 s :=
  isVerticalPolyOn_const 1

lemma isVerticalPoly_one : IsVerticalPoly 1 :=
  isVerticalPoly_const 1

variable {ι : Type*} {u : Finset ι} {g : ι → Mer}

lemma IsVerticalPolyOn.prod (h : ∀ i ∈ u, (g i).IsVerticalPolyOn s) :
    (∏ i ∈ u, g i).IsVerticalPolyOn s :=
  Finset.prod_induction g (IsVerticalPolyOn · s) (fun _ _ => IsVerticalPolyOn.mul) isVerticalPolyOn_one h

lemma IsVerticalPoly.prod (h : ∀ i ∈ u, (g i).IsVerticalPoly) :
    (∏ i ∈ u, g i).IsVerticalPoly :=
  fun a b => IsVerticalPolyOn.prod fun i hi => h i hi a b

end Mer
end OAI.NumberTheory.Langlands
