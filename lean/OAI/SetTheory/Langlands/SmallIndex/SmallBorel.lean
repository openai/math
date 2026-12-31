module

public import OAI.SetTheory.Langlands.SmallIndex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Cardinality bounds in Polish spaces
-/

@[expose] public section

noncomputable section

namespace OAI.SetTheory.Langlands.SmallIndex

open MeasureTheory TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuousMaps [SeparableSpace X] [Nonempty X] [T2Space Y]
    (h : SmallIndex Y) : SmallIndex C(X,Y) := by
  refine h.seq.inj (fun f n => f (denseSeq X n)) (fun f g e => ?_)
  exact DFunLike.coe_injective ((denseRange_denseSeq X).equalizer f.continuous g.continuous e)

variable (X Y) [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

theorem polish : SmallIndex X := by
  have h : AnalyticSet (Set.univ : Set X) := MeasurableSet.univ.analyticSet
  rw [AnalyticSet] at h
  rcases h with h | ⟨f, _, hf⟩
  · exact real.inj (fun _ => 0) (fun x _ _ => (show x ∈ (∅ : Set X) by rw [← h]; trivial).elim)
  · exact (countable ℕ).seq.surj f (Set.range_eq_univ.mp hf)

theorem measurableSets : SmallIndex {s : Set X // MeasurableSet s} := by
  let F := C(ℕ → ℕ, X)
  let s : Option F → Set X
    | none => ∅
    | some f => Set.range f
  have key (t : {s : Set X // MeasurableSet s}) : ∃ f, s f = t.val := by
    have h := t.property.analyticSet
    rw [AnalyticSet] at h
    rcases h with e | ⟨f,u,v⟩
    · exact ⟨none,e.symm⟩
    · exact ⟨some ⟨f,u⟩,v⟩
  choose f hf using key
  exact (polish X).continuousMaps.option.inj f
    (fun a b h => Subtype.ext ((hf a).symm.trans ((congrArg s h).trans (hf b))))

theorem measurableMaps [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    SmallIndex {f : X → Y // Measurable f} := by
  refine (measurableSets (X × Y)).inj (fun f => ⟨{p | f.val p.1 = p.2},
    measurableSet_eq_fun (f.property.comp measurable_fst) measurable_snd⟩) ?_
  intro f g h
  refine Subtype.ext (funext fun x => ?_)
  exact ((Set.ext_iff.mp (congrArg Subtype.val h)) (x,g.val x)).mpr rfl

end OAI.SetTheory.Langlands.SmallIndex
