module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FieldsDefs

/-! # Capturing KZ tuples effectively -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep Groups MumfordTate
open scoped KZScope PeriodScope

local notation "B" => (⊥ : IntermediateField ℚ ℂ)

private lemma mem_adjoin {n : Type} [DecidableEq n] [Fintype n]
    (P : GL n ℂ) {x : ℂ} (hx : x ∈ matrixField B P) :
    x ∈ IntermediateField.adjoin qbar (Set.range (glEntries P)) := by
  let L := IntermediateField.adjoin qbar (Set.range (glEntries P))
  let L' : IntermediateField B ℂ :=
    { L with algebraMap_mem' := fun b => L.algebraMap_mem ⟨_, bot_le (a := qbar) b.property⟩ }
  have : matrixField B P ≤ L' :=
    matrixField_le_iff.mpr fun i j =>
      IntermediateField.subset_adjoin qbar (Set.range (glEntries P)) ⟨(false,i,j),rfl⟩
  exact this hx

lemma can_glExpression [Toolkit] : Can (
    EIX n, INPUT (P : GL n ℂ) (x : ℂ),
      ALL _ : x ∈ IntermediateField.adjoin qbar (Set.range (glEntries P)),
        glExpression P x) := by
  eff_intro' n P x h
  eff_search
  · obtain ⟨r,s,rfl⟩ := (IntermediateField.mem_adjoin_range_iff ..).mp h
    by_cases hs : MvPolynomial.aeval (glEntries P) s = 0
    · exact ⟨(0,1),by simp [hs]⟩
    exact ⟨(r,s),hs,rfl⟩
  · eff
  · eff

theorem capture [KZ.Fields] [Toolkit] (pp : PP) [Rich pp] :
    GeoCapture (Geometric pp) := by
  eff_intro ι _ _ x f d
  eff_have : getE x
  · eff_apply d eff_stop
  have hx (i) : x i ∈ (GeometricAt pp B).periodField :=
    (KZ.Fields.sys pp bot_le).ge ((KZAPI.frac _).mp ((eff_pi_finite f.can x).mp d.can i))
  eff_obtain a ha : FIND a : ProperAnchor, ∀ i,
      x i ∈ IntermediateField.adjoin qbar (Set.range (glEntries (a.sys pp B).P))
  · eff_search
    · obtain ⟨n,X,hX,h⟩ := (Rich.closed (pp := pp)).tens B |>.capture_periodField x hx
      obtain ⟨a,ha⟩ := Rich.generated hX
      exact ⟨a, fun i => mem_adjoin _ (ha.matrixField_le (h i))⟩
    · eff
    · simp_rw [IntermediateField.mem_adjoin_range_iff]
      eff
  eff_use .of a.idx
  eff_use a.sys pp B
  eff_split
  · eff_change finData a.idx; eff
  eff_split
  · eff_apply build_sysPeriodData _ _ _ _ (Rich.proper a B)
    eff
  eff_intro i
  eff_apply can_glExpression _ _ _ (ha i) <;> eff

end OAI.NumberTheory.Transcendence.Effective.Anchor
