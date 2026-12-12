module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA

/-! # Algorithm rules for the three-block flag -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix MumfordTate.M

/-- Dimensions of a probe. -/
scoped macro "EDIMS " xs:ident+ ", " t:term : term =>
  xs.foldrM (init := t) fun x t =>
    `(ALL ($x:ident : Type) [ERep $x] [Fintype $x] [DecidableEq $x],
      finData $x ⟶ₑ $t)

local macro "VARS " xs:ident+ ", " t:term : term =>
  xs.foldrM (init := t) fun x t => `(ALL ($x:ident : Type) [ERep $x], $t)

private lemma good_iff {U F T R : Type} [CommRing R] [Fintype F]
    (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) (b c : Matrix F F R)
    (s : R) (t : Matrix T T R) :
    IsGood A b c s t ↔
    (A.toBlocks₂₁ = 0 ∧ A.toBlocks₂₂.toBlocks₁₂ = 0) ∧
      (fblock A)ᵀ * c * fblock A = s • b ∧ tblock A = t :=
  ⟨fun ⟨⟨h,i⟩,j,k⟩ => ⟨⟨h,i⟩,j,k⟩, fun ⟨⟨h,i⟩,j,k⟩ => ⟨⟨h,i⟩,j,k⟩⟩

@[effect] lemma can_fblock :
    Can (VARS U F T R, INPUT x : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R, getE (fblock x)) := by
  unfold fblock
  eff

@[effect] lemma can_tblock :
    Can (VARS U F T R, INPUT x : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R, getE (tblock x)) := by
  unfold tblock
  eff

@[effect] lemma can_readVec :
    Can (VARS U F T R, INPUT x : (U ⊕ F ⊕ T) → R, getE (readVec x)) := by
  unfold readVec
  eff

@[effect] lemma can_fpart :
    Can (VARS U F T R, INPUT x : (U ⊕ F ⊕ T) → R, getE (fpart x)) := by
  unfold fpart
  eff

@[effect] lemma can_isGood :
    Can (EDIMS U F T, VARS R, ALL [CommRing R],
      ringOps R ⟶ₑ decEqE R ⟶ₑ
      INPUT A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R,
      INPUT b c s t, getE (IsGood A b c s t)) := by
  simp only [good_iff]
  eff

variable [ESABase]

@[effect] lemma esa.toBlocks₁₁ :
    Can (ECODE X R, VARS m n o p, SAINPUT f : X → Matrix (m ⊕ n) (o ⊕ p) R,
      esa (fun x => (f x).toBlocks₁₁)) := by
  unfold Matrix.toBlocks₁₁
  esa_eff

@[effect] lemma esa.toBlocks₁₂ :
    Can (ECODE X R, VARS m n o p, SAINPUT f : X → Matrix (m ⊕ n) (o ⊕ p) R,
      esa (fun x => (f x).toBlocks₁₂)) := by
  unfold Matrix.toBlocks₁₂
  esa_eff

@[effect] lemma esa.toBlocks₂₁ :
    Can (ECODE X R, VARS m n o p, SAINPUT f : X → Matrix (m ⊕ n) (o ⊕ p) R,
      esa (fun x => (f x).toBlocks₂₁)) := by
  unfold Matrix.toBlocks₂₁
  esa_eff

@[effect] lemma esa.toBlocks₂₂ :
    Can (ECODE X R, VARS m n o p, SAINPUT f : X → Matrix (m ⊕ n) (o ⊕ p) R,
      esa (fun x => (f x).toBlocks₂₂)) := by
  unfold Matrix.toBlocks₂₂
  esa_eff

@[effect] lemma esa_fblock :
    Can (ECODE X R, VARS U F T, SAINPUT f : X → Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R,
      esa (fun x => fblock (f x))) := by
  unfold fblock
  esa_eff

@[effect] lemma esa_tblock :
    Can (ECODE X R, VARS U F T, SAINPUT f : X → Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R,
      esa (fun x => tblock (f x))) := by
  unfold tblock
  esa_eff

@[effect] lemma esa.isGood :
    Can (ECODE X R, EDIMS U F T, ALL [CommRing R],
      saEq R ⟶ₑ saAdd R ⟶ₑ saMul R ⟶ₑ
      SAINPUT f : X → Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R,
      SAINPUT b c : X → Matrix F F R, SAINPUT s : X → R,
      SAINPUT t : X → Matrix T T R,
      esa (fun x => IsGood (f x) (b x) (c x) (s x) (t x))) := by
  simp only [good_iff]
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
