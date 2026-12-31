module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
public import OAI.NumberTheory.Langlands.Evaluators

/-! Motion evaluation and its stabilized place. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MotionEval

open FundamentalCurve Tower

variable [HaveStabCompat] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
variable {p : Nat.Primes} (ω : MotionEval T.K p)

def anchor : PlacePt T.K := (Level.full (T := T)).compactPt (some p) ω

lemma stab_anchor : ω.stab = ω.anchor.D :=
  ω.stab_eq

lemma rational_anchor : ω.anchor.rational = FinPlace.ratEquiv.symm p := by
  rw [PlacePt.rational_eq_label]
  unfold anchor
  erw [PlacePt.asCompactPt,Level.label_compactPt]
  rfl

lemma anchor_sector (F : GField) :
    ω.anchor.place F.base = B.sector p ω F := T.place_eq_sector p ω F

lemma anchored {x : PlacePt T.K} (h : x.rational = FinPlace.ratEquiv.symm p) :
    ∃ ω : MotionEval T.K p, ω.anchor = x := by
  change x.asCompactPt ∈ Set.range ((Level.full (T := T)).compactPt (some p))
  rw [Level.range_compactPt]
  rw [PlacePt.rational_eq_label] at h
  exact Place.ratEquiv.symm.injective h

end OAI.NumberTheory.Langlands.MotionEval
