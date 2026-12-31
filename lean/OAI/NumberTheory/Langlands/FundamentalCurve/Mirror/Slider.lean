module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.ED.Code.Deck

/-! Phase shifts indexed by pairs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

variable {d : Type} {C : Ac} {X : C}

abbrev Slider (d : Type) (X : C) := (d → P) → (d → P) → Mor X X

namespace Slider

def path (v : Slider d X) (p a b s) := v (along p a s) (along p b s)

variable [Fintype d] [Phases] [Space C]

structure Fits (v : Slider d X) (T : Matrix d d ℤ) : Prop where
  same (a) : v a a = aid X
  seq (a b c) : v a b ≫ₐ v b c = v a c
  line (a p b s) {l} (hl : Period l) :
    v a (along p b (s+l)) =
      (multiplier (deg T p) (twist T 0 p b) l s)⁻¹ • v a (along p b s)

variable {T : Matrix d d ℤ} {v : Slider d X} (h : v.Fits T)
include h

lemma Fits.iso (a b) : (v a b).IsIso :=
  ⟨v b a, (h.seq ..).trans (h.same _), (h.seq ..).trans (h.same _)⟩

variable [PhaseLaws]


lemma Fits.phase (ht : T.IsSymm) (a b) {l} (hl : Periods l) :
    v a (b+l) = (deck T 0 l b)⁻¹ • v a b := by
  have single (p b) {s} (hs : Period s) :
      v a (b + s • vp p) = (deck T 0 (s • vp p) b)⁻¹ • v a b := by
    have := h.line a p b 0 hs
    rw [zero_add, ← deck_along _ _ _ _ hs, along_zero] at this
    exact this
  obtain ⟨p, q, rfl⟩ := hl.decompose
  rw [deck_add ht _ ((Periods.of_vp _).smul period_one) ((Periods.of_vp _).smul period_I),
    add_comm (_ • vp p), ← add_assoc, single _ _ period_one, single _ _ period_I, mul_inv,
    mul_smul]

/-- Compensation making v-adjustments consistent with curve twists. -/
lemma Fits.path_deck (p a b s) {l} (hl : Period l) :
    v.path p a b (s+l) = multiplier 0 (-twist T 0 p (b-a)) l s • v.path p a b s := by
  have he : twist T 0 p a = -twist T 0 p (b-a) + twist T 0 p b := by
    simp [twist, mulVec_sub, dotProduct_sub]
  have ha : v (along p a (s+l)) (along p a s) =
      multiplier (deg T p) (twist T 0 p a) l s • aid X := by
    have := h.line (along p a (s+l)) p a s hl
    rw [← h.same (along p a (s+l)), this, smul_inv_smul₀ (multiplier_ne _ _ _ _)]
  rw [path, path, ← h.seq _ (along p a s), h.line _ _ _ _ hl, ha,
    Space.smul_seq, Mor.aid_seq, he,
    show deg T p = 0 + deg T p from (zero_add _).symm,
    multiplier_mul, zero_add, mul_smul, smul_inv_smul₀ (multiplier_ne _ _ _ _)]

end Slider

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
