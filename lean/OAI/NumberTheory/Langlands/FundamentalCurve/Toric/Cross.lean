module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Relative gaps on tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {v : R.Place} {t ε : ℝ} {A B C : R.Bundle}

lemma close_iff (X Y : A.Cut) :
    CloseTo v t A X Y ε ↔
      (1 - ε) * rk (sp v t A X) ≤ rk (sp v t A X ⊓ sp v t A Y) := by
  rw [CloseTo, ← mul_le_mul_iff_right₀ v.weight_pos, mul_left_comm, v.weight_mul_len,
    v.weight_mul_len]
  rfl

lemma close_gap (X Y : A.Cut) :
    CloseTo v t A X Y ε ↔ gap (sp v t A X) (sp v t A Y) ≤ ε * rk (sp v t A X) := by
  rw [close_iff, gap, sub_mul, one_mul, sub_le_comm]

lemma close_inf {ε₁ ε₂} {X Y₁ Y₂ Y : A.Cut}
    (h : CloseTo v t A X Y₁ ε₁) (k : CloseTo v t A X Y₂ ε₂)
    (m : sp v t A Y₁ ⊓ sp v t A Y₂ ≤ sp v t A Y) :
    CloseTo v t A X Y (ε₁ + ε₂) := by
  rw [close_gap] at h k ⊢
  rw [add_mul]
  refine (gap_anti_right m _).trans ?_
  have s := gap_sup_add_gap_inf (sp v t A X) (sp v t A X) (sp v t A Y₁) (sp v t A Y₂)
  rw [inf_idem] at s
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans (s.trans (add_le_add h k))


section

variable [v.canSpec.Good]

lemma close_le {X Y : A.Cut} (h : X ≤ Y) : CloseTo v t A X Y 0 := by
  rw [close_gap, zero_mul, gap_nonpos]
  exact v.canSpec.sp_mono _ _ _ h

lemma close_push (A B : R.Bundle) (e : IsoA A.obj B.obj) (X Y : A.Cut) :
    CloseTo v t A X Y ε ↔
      CloseTo v t B ((A.map B e.hom).push X) ((A.map B e.hom).push Y) ε := by
  have m (U : A.Cut) : ((v.reduce (-t) 0).map e.hom).push (sp v t A U) =
      sp v t B ((A.map B e.hom).push U) := by
    refine le_antisymm (v.canSpec.push_sp_le _ _ _ _ _ le_rfl) ?_
    have h := v.canSpec.push_sp_le (-t) 0 B A e.inv
      (X := (A.map B e.hom).push U) (Y := U)
      (by rw [← Mor.seq_push, ← A.map_seq, e.hom_inv, A.map_aid, Mor.aid_push])
    have k := ((v.reduce (-t) 0).map e.hom).push_mono h
    rwa [← Mor.seq_push, ← AF.map_seq, e.inv_hom, AF.map_aid, Mor.aid_push] at k

  have mh := ((v.reduce (-t) 0).map_isIso e.hom_isIso).monic
  have mr (U) : rk (((v.reduce (-t) 0).map e.hom).push U) = rk U :=
    R.deg_push_of_monic mh U
  rw [close_iff, close_iff, ← m, ← m, ← mh.push_inf, mr, mr]

lemma close_pull (A B : R.Bundle) (e : IsoA A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    CloseTo v t A X ((A.map B e.hom).pull Y) ε ↔
      CloseTo v t B ((A.map B e.hom).push X) Y ε := by
  rw [close_push A B e, (A.map_isIso B e.hom_isIso).epic.push_pull]

end

class CrossAPI : Prop where
  left {R : Arith} {v : R.Place} [v.canSpec.Good] {t ε : ℝ}
    (A B : R.Bundle) (X X' : A.Cut) (Y : B.Cut) :
      B.Rational Y → 0 < rk Y →
      (CloseTo v t (A.tensor B) (X.tensor Y) (X'.tensor ⊤) ε ↔ CloseTo v t A X X' ε)

variable [v.canSpec.Good] [CrossAPI]

lemma close_right (A B : R.Bundle) (X : A.Cut) (Y Y' : B.Cut)
    (hx : A.Rational X) (hp : 0 < rk X) :
    CloseTo v t (A.tensor B) (X.tensor Y) (.tensor ⊤ Y') ε ↔ CloseTo v t B Y Y' ε := by
  rw [close_push _ (B.tensor A) (tBraid ..), A.map_tBraid_hom B, Sb.braid_push_tensor,
    Sb.braid_push_tensor]
  exact CrossAPI.left B A Y Y' X hx hp


lemma close_vu (A B C : R.Bundle) (X : A.Cut) (Y : B.Cut) (Z : C.Cut)
    (U : (A.tensor B).Cut) (hz : C.Rational Z) (hp : 0 < rk Z) :
    CloseTo v t (A.tensor (B.tensor C)) (X.tensor (Y.tensor Z)) (Tri.vu C.gen U) ε ↔
      CloseTo v t (A.tensor B) (X.tensor Y) U ε := by
  have h := close_pull (v := v) (t := t) (ε := ε)
    (A.tensor (B.tensor C)) ((A.tensor B).tensor C) (tAssoc ..).symm
    (X.tensor (Y.tensor Z)) (U.tensor ⊤)
  rw [IsoA.symm_hom, A.map_tAssoc_inv] at h
  rw [Tri.vu, h, ← X.assoc_push_tensor, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  exact CrossAPI.left (A.tensor B) C _ _ Z hz hp

lemma close_vh (A B C : R.Bundle) (X : A.Cut) (Y : B.Cut) (Z : C.Cut)
    (U : (A.tensor C).Cut) (hy : B.Rational Y) (hp : 0 < rk Y) :
    CloseTo v t (A.tensor (B.tensor C)) (X.tensor (Y.tensor Z)) (Tri.vh B.gen U) ε ↔
      CloseTo v t (A.tensor C) (X.tensor Z) U ε := by
  have h := close_pull (v := v) (t := t) (ε := ε)
    (A.tensor (B.tensor C)) (A.tensor (C.tensor B)) ((IsoA.refl _).tensor (tBraid ..))
    (X.tensor (Y.tensor Z)) (Tri.vu B.gen U)
  rw [show ((IsoA.refl A.obj).tensor (tBraid B.obj C.obj)).hom =
    aid _ ⊗ₐ (tBraid B.obj C.obj).hom by rfl, Arith.Bundle.map_tensor, A.map_aid,
    B.map_tBraid_hom] at h

  rw [Tri.vh, h, Sb.push_tensor, Mor.aid_push, Sb.braid_push_tensor]
  exact close_vu A C B X Z Y U hy hp

lemma close_bridge (A B C : R.Bundle)
    (X : A.Cut) (Y : B.Cut) (Z : C.Cut)
    (hx : A.Rational X) (hy : B.Rational Y) (hz : C.Rational Z)
    (xp : 0 < rk X) (yp : 0 < rk Y) (zp : 0 < rk Z)
    {U : (A.tensor B).Cut} {V : (A.tensor C).Cut} {W : (B.tensor C).Cut}
    {δ ε : ℝ}
    (h₁ : CloseTo v t (A.tensor B) (X.tensor Y) U δ)
    (h₂ : CloseTo v t (A.tensor C) (X.tensor Z) V ε)
    (h : let s := sp v t (A.tensor (B.tensor C))
      s (Tri.vu C.gen U) ⊓ s (Tri.vh B.gen V) ≤ s (.tensor ⊤ W)) :
    CloseTo v t (B.tensor C) (Y.tensor Z) W (δ + ε) :=
  (close_right A (B.tensor C) X _ _ hx xp).mp
    (close_inf ((close_vu A B C X Y Z U hz zp).mpr h₁)
      ((close_vh A B C X Y Z V hy yp).mpr h₂) h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
