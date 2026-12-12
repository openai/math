module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PFCode
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Expr
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-!
# External period-field coverage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

private lemma step_closed {x s : List ℂ}
    (hx : ∀ z ∈ x, z ∈ periodField) (hs : ∀ z ∈ s, z ∈ periodField)
    (i : ℕ) {t} (ht : step x s i = some t) : ∀ z ∈ t, z ∈ periodField := by
  match i with
  | 0 | 1 =>
    rw [step, Option.some.injEq] at ht
    subst t; simpa using hs
  | 2 | 3 | 4 | 5 =>
    match s with
    | [] | [_] => simp [step] at ht
    | b :: a :: s =>
      simp only [step] at ht
      try split at ht <;> try contradiction
      cases ht
      simp only [List.forall_mem_cons] at hs ⊢
      refine ⟨?_, hs.2.2⟩
      first
      | exact add_mem hs.2.1 hs.1
      | exact sub_mem hs.2.1 hs.1
      | exact mul_mem hs.2.1 hs.1
      | exact div_mem hs.2.1 hs.1
  | i+6 =>
    rw [step, Option.map_eq_some_iff] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    simpa using And.intro (hx z (List.mem_of_getElem? hz)) hs

lemma eval_closed {x : List ℂ} (hx : ∀ z ∈ x, z ∈ periodField)
    {e z} (h : eval x e = some z) : z ∈ periodField := by
  have hs : e.foldlM (step x) [] = some [z] := by
    unfold eval at h
    split at h
    · cases h; assumption
    · contradiction
  clear h
  suffices ∀ s : List ℂ, (∀ z ∈ s, z ∈ periodField) →
      e.foldlM (step x) s = some [z] → z ∈ periodField from this [] (by simp) hs
  clear hs
  induction e with
  | nil =>
    intro s h hs
    cases hs; exact h _ (by simp)
  | cons i e ih =>
    intro s h hs
    rw [List.foldlM_cons] at hs
    obtain ⟨t, ht, he⟩ := Option.bind_eq_some_iff.mp hs
    exact ih _ (step_closed hx h _ ht) he

lemma period_list_closed (cov : Coverage) (ps : List PeriodCode) {zs}
    (h : ps.mapM period = some zs) : ∀ z ∈ zs, z ∈ periodField := by
  induction ps generalizing zs with
  | nil => cases h; simp
  | cons p ps ih =>
    cases hp : period p with
    | none => simp [hp] at h
    | some z =>
      cases hs : ps.mapM period <;> simp [hp, hs] at h
      subst zs
      exact List.forall_mem_cons.mpr
        ⟨to_periodField ((cov.2.2.2.2 z).mpr ⟨p, hp⟩), ih hs⟩

lemma assemblyStepPFCoverage (cov : Coverage) : PFCoverage := by
  intro z
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_periodField_iff.mp h
    obtain ⟨p, hp⟩ := (cov.2.2.2.2 x).mp hx
    obtain ⟨q, hq⟩ := (cov.2.2.2.2 y).mp hy
    by_cases he : y = 0
    · rw [he, div_zero]
      exact ⟨⟨[], [0]⟩, (Represents.zero []).result⟩
    · refine ⟨⟨[p, q], [6, 7, 5]⟩, ?_⟩
      simpa [decodePF, hp, hq, he] using
        ((Represents.var [x, y] 0).div (Represents.var [x, y] 1)).result
  · rintro ⟨⟨ps, e⟩, h⟩
    obtain ⟨zs, hzs, he⟩ := Option.bind_eq_some_iff.mp h
    exact eval_closed (period_list_closed cov ps hzs) he

end OAI.NumberTheory.Transcendence.KZ.Relations
