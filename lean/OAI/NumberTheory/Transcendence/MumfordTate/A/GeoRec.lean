module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-!
# Recursion on GeoExpr inputs
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective
open Groups MumfordTate

namespace GeoExpr

variable {K : IntermediateField ℚ ℂ}

def depth : ∀ {i}, GeoExpr K i → ℕ
  | _, .leaf _ => 0
  | _, .unit => 0
  | _, .sum f g => f.depth + g.depth + 1
  | _, .tens f g => f.depth + g.depth + 1
  | _, .dual f => f.depth + 1
  | _, .sub f _ => f.depth + 1
  | _, .quot f _ => f.depth + 1

lemma can_index_tag : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K] (seed : SysData)
      (i : EFI) (e : GeoExpr K i),
      e.input seed ⟶ₑ getE i ∧ₑ getE e.tag) := by
  eff_intro K _ seed i e h
  rw [input.eq_def] at h
  eff

/-- Process expressions recursively. When processing e, may assume
the output D has already been computed on the child(ren).
At each constructor we also give the leaf seed, matrix etc., and index data. -/
lemma can_process : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K] (seed : SysData)
    (D : (i : EFI) → GeoExpr K i → ETask),
    (ALL i X, getE i ⟶ₑ seed K X ⟶ₑ D i (.leaf X)) ⟶ₑ
    D _ .unit ⟶ₑ
    (ALL i j f g, getE i ⟶ₑ getE j ⟶ₑ D i f ⟶ₑ D j g ⟶ₑ D _ (f.sum g)) ⟶ₑ
    (ALL i j f g, getE i ⟶ₑ getE j ⟶ₑ D i f ⟶ₑ D j g ⟶ₑ D _ (f.tens g)) ⟶ₑ
    (ALL i f, getE i ⟶ₑ D i f ⟶ₑ D _ f.dual) ⟶ₑ
    (ALL i j f b, getE i ⟶ₑ getE j ⟶ₑ D i f ⟶ₑ getE b ⟶ₑ D j (f.sub b)) ⟶ₑ
    (ALL i j f b, getE i ⟶ₑ getE j ⟶ₑ D i f ⟶ₑ getE b ⟶ₑ D j (f.quot b)) ⟶ₑ
    ALL i e, e.input seed ⟶ₑ D i e) := by
  eff_intro K _ seed D leaf unit sum tens dual sub quot
  eff_rec ih on i e => e.depth
  eff_intro h
  eff_have htag := can_index_tag K seed i e
  · eff
  eff_cases h0 : e.tag = 0
  · eff
  · cases e <;> cases h0
    rw [input] at h
    eff_apply leaf <;> eff
  eff_cases h1 : e.tag = 1
  · eff
  · cases e <;> cases h1
    eff_apply unit
  eff_cases h2 : e.tag = 2
  · eff
  · cases e <;> cases h2
    rename_i a b f g
    rw [input] at h
    eff_apply sum
    · eff_apply can_index_tag K seed _ f eff_fst
      eff
    · eff_apply can_index_tag K seed _ g eff_fst
      eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
  eff_cases h3 : e.tag = 3
  · eff
  · cases e <;> cases h3
    rename_i a b f g
    rw [input] at h
    eff_apply tens
    · eff_apply can_index_tag K seed _ f eff_fst
      eff
    · eff_apply can_index_tag K seed _ g eff_fst
      eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
  eff_cases h4 : e.tag = 4
  · eff
  · cases e <;> cases h4
    rw [input] at h
    eff_apply dual
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
  eff_cases h5 : e.tag = 5
  · eff
  · cases e <;> cases h5
    rename_i a f b
    rw [input] at h
    eff_apply sub
    · eff_apply can_index_tag K seed _ f eff_fst
      eff
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff
  eff_cases h6 : e.tag = 6
  · eff
  · cases e <;> cases h6
    rename_i a f b
    rw [input] at h
    eff_apply quot
    · eff_apply can_index_tag K seed _ f eff_fst
      eff
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff
  eff_abort
  cases e <;> simp [tag] at *

end GeoExpr
end OAI.NumberTheory.Transcendence.Effective
