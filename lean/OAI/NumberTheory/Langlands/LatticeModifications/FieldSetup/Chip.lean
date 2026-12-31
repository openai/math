module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LabelCoeff

/-!
# Testing weights on fan-map chips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Plaques

variable {F : Type} [Field F] [NumberField F] [HaveLocale]
  {S : FieldSetup F} {p : Nat.Primes}

namespace FanMap

variable (s : S.FanMap) (l : S.Scope p)

def chip : l.weightsUnram :=
  letI := l.action
  have h := (l.smallUnram_iff _).mpr (s.land_unram l)
  ⟨l.labels.chip h.1, l.labels.chip_fixed _ h.1 h.2⟩

lemma chip_val : (s.chip l).val.val = ind s.land :=
  rfl

lemma weightsUnit_chip :
    letI := (l.setting Unit).action
    l.weightsUnit (s.chip l).val =
      (l.setting Unit).plaques.chip (s.small_panel l) :=
  letI := l.action
  l.geometry_OK.oneWeight_chip ((l.smallUnram_iff _).mpr (s.land_unram l)).1

end FanMap

theorem Scope.span_chip (l : S.Scope p) :
    (Submodule.span ℂ (Set.range fun s : S.FanMap => s.chip l)).topologicalClosure = ⊤ := by
  let := l.action
  let W := Submodule.span ℂ (Set.range fun s : S.FanMap => s.chip l)
  let T := W.topologicalClosure
  refine top_unique fun x _ => ?_
  change x ∈ T
  suffices ∃ y, (y : l.weightsUnram) ∈ T ∧ y.val = x.val from
    this.elim fun y e => (Subtype.ext e.2 : y = x) ▸ e.1
  refine l.labels.fixed_test _ l.unitK_co.isCompact
    (fun z => ∃ y, (y : l.weightsUnram) ∈ T ∧ y.val = z) ?_ ⟨0, T.zero_mem, rfl⟩ ?_ ?_ ?_ x.property
  · have c : IsClosed (T : Set l.weightsUnram) := W.isClosed_topologicalClosure
    exact (l.labels.weightsFixed_closed l.unitK).isClosedEmbedding_subtypeVal.isClosedMap _ c
  · intro s sm fix
    obtain ⟨t, rfl⟩ := FanMap.exists_of_unram l ((l.smallUnram_iff _).mp ⟨sm, fix⟩)
    exact ⟨t.chip l, W.le_topologicalClosure (Submodule.subset_span ⟨t, rfl⟩), rfl⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, T.add_mem ha hb, rfl⟩
  · rintro z _ ⟨a, ha, rfl⟩
    exact ⟨z • a, T.smul_mem z ha, rfl⟩

theorem Scope.ext_chip (l : S.Scope p)
    {f g : l.weightsUnram →L[ℂ] ℂ}
    (h : ∀ s : S.FanMap, f (s.chip l) = g (s.chip l)) :
    f = g := by
  have d : Dense (Submodule.span ℂ (Set.range fun s : S.FanMap => s.chip l) :
      Set l.weightsUnram) := fun x => show x ∈ (Submodule.span ℂ _).topologicalClosure from
        l.span_chip.ge Submodule.mem_top
  exact ContinuousLinearMap.ext_on d (by rintro _ ⟨t, rfl⟩; exact h t)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
