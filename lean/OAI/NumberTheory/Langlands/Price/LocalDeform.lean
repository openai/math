module

public import OAI.NumberTheory.Langlands.Price.ScoreAPI
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small deformation

We use the single-score tilt to define each cut separately. This file
proves positivity and consistency across cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C : TriCat.{0}} {P : Price C} {W : C → ℂ}
  {X Y A B : C} {p q : ℝ}

/-- Margin lemma used throughout. -/
lemma sign (err : P.Error W (1/8))
    (h : P.High (p+1/12) X) (l : P.Low (p+1-1/12) X) (nz : ¬ IsZero X) :
    0 < turnIm p (W X) := by
  refine err.turnIm_pos (b := 1/12) (by norm_num) (by norm_num) ?_ ⟨P.high_ge h,l⟩ nz
  refine lt_of_lt_of_le ?_ (Real.mul_le_sin (by positivity) (by linarith [Real.pi_pos]))
  field_simp; norm_num

structure Draft (P : Price C) (W : C → ℂ) where
  charge : IsCharge W
  err : P.Error W (1/8)
  c (p : ℝ) : ScoreCut P (fun X => turnIm p (W X)) (p-1/6) (p+1/6)

namespace Draft

variable (s : Draft P W)

/- Replace high and low by replete versions via orthogonality. -/

def Hi (p : ℝ) (X : C) : Prop := ∀ ⦃Y⦄, (s.c p).Low Y → ∀ f : X ⟶ Y, f = 0

def Lo (p : ℝ) (X : C) : Prop := ∀ ⦃Y⦄, s.Hi p Y → ∀ f : Y ⟶ X, f = 0

lemma high_hi (h : (s.c p).High X) : s.Hi p X := fun _ l => (s.c p).orth h l

lemma low_lo (l : (s.c p).Low X) : s.Lo p X := fun _ h => h l

lemma old_hi (h : P.High (p+1/6) X) : s.Hi p X :=
  s.high_hi ((s.c _).high_in h)

lemma hi_old (h : s.Hi p X) : P.High (p-1/6) X :=
  P.high_of_orth fun _ l => h ((s.c _).low_in l)

lemma hi_iso (h : s.Hi p X) (e : X ≅ Y) : s.Hi p Y := by
  intro Z l f
  rw [← cancel_epi e.hom, comp_zero]
  exact h l _

lemma lo_iso (h : s.Lo p X) (e : X ≅ Y) : s.Lo p Y := by
  intro Z l f
  rw [← cancel_mono e.inv, zero_comp]
  exact h l _

lemma hi_ext (t : C.ext A X B) (a : s.Hi p A) (b : s.Hi p B) : s.Hi p X :=
  fun _ l => t.left (a l) (b l)

lemma hi_pos (h : s.Hi p X) (l : P.Low (p+1/6) X) (nz : ¬ IsZero X) :
    0 < turnIm p (W X) := by
  obtain ⟨A,B,a,b,t⟩ := (s.c p).cut X
  obtain ⟨D,u⟩ := C.exists_susp A
  have hd := s.old_hi (p := p) (P.high_shift u ((s.c p).high_out a) (by linarith))
  have hb := s.hi_ext (t.rot u) h hd
  obtain ⟨e⟩ := t.iso₁ ((IsZero.iff_id_eq_zero _).mpr (hb b _))
  rw [← s.charge.iso e]
  exact (s.c _).pos a (P.low_iso l e.symm) (fun z => nz (z.of_iso e.symm))

lemma lo_nonpos (l : s.Lo p X) (h : P.High (p-1/6) X) :
    turnIm p (W X) ≤ 0 := by
  obtain ⟨A,B,a,b,t⟩ := (s.c p).cut X
  obtain ⟨D,u⟩ := C.exists_loop B
  have bd := P.low_shift (q := p-1/6) u ((s.c p).low_out b) (by linarith)
  have hd := s.low_lo ((s.c p).low_in bd)
  have ha := s.high_hi a
  obtain ⟨e⟩ := t.iso₂ ((IsZero.iff_id_eq_zero _).mpr
    ((t.rot' u).right (hd ha) (l ha) _))
  rw [s.charge.iso e]
  exact (s.c _).nonpos b (P.high_iso h e)

/-- Quotient test. -/
lemma test :
    s.Hi p X ↔ P.High (p-1/6) X ∧
      ∀ B D, C.ext X B D → P.High (p+1/2) D → P.Low (p+1/6) B →
        ¬ IsZero B → 0 < turnIm p (W B) := by
  constructor
  · intro h
    exact ⟨s.hi_old h, fun _ _ t d => s.hi_pos
      (s.hi_ext t h (s.old_hi (P.high_mono d (by linarith))))⟩
  · rintro ⟨h,k⟩
    obtain ⟨A,B,a,b,t⟩ := (s.c p).cut X
    obtain ⟨D,u⟩ := C.exists_susp A
    have d := P.high_shift (q := p+1/2) u ((s.c p).high_out a) (by linarith)
    have hb := P.high_ext (t.rot u) h (P.high_mono d (by linarith))
    have z : IsZero B := by
      by_contra n
      exact (k _ _ (t.rot u) d ((s.c _).low_out b) n).not_ge ((s.c _).nonpos b hb)
    exact s.hi_iso (s.high_hi a) (t.iso₁ z).some

lemma hi_susp (u : C.susp X Y) : s.Hi (p+1) Y ↔ s.Hi p X := by
  rw [s.test, s.test, show p+1-1/6 = p-1/6+1 by ring,
    show p+1+1/2 = p+1/2+1 by ring, show p+1+1/6 = p+1/6+1 by ring, P.high_susp u]
  apply and_congr_right'

  have aux {B B'} (v : C.susp B B') :
      turnIm (p+1) (W B') = turnIm p (W B) := by
    rw [s.charge.susp v, turnIm_add_one, turnIm_neg, neg_neg]
  constructor
  · intro h B D
    obtain ⟨B',v⟩ := C.exists_susp B
    obtain ⟨D',w⟩ := C.exists_susp D
    specialize h B' D'
    rwa [u.ext_iff v w, P.high_susp w, P.low_susp v, v.isZero_iff, aux v] at h
  · intro h B' D'
    obtain ⟨B,v⟩ := C.exists_loop B'
    obtain ⟨D,w⟩ := C.exists_loop D'
    rw [u.ext_iff v w, P.high_susp w, P.low_susp v, v.isZero_iff, aux v]
    exact h _ _

lemma lo_susp (u : C.susp X Y) : s.Lo (p+1) Y ↔ s.Lo p X := by
  constructor
  · intro l B h
    obtain ⟨_,v⟩ := C.exists_susp B
    exact (v.hom_zero u).mp (l ((s.hi_susp v).mpr h))
  · intro l B h
    obtain ⟨_,v⟩ := C.exists_loop B
    exact (v.hom_zero u).mpr (l ((s.hi_susp v).mp h))

lemma old_hi' (h : P.High (p+1/12) X) : s.Hi p X := by
  refine s.test.mpr ⟨P.high_mono h (by linarith), ?_⟩
  intro B D t d l
  exact sign s.err (P.high_ext t h (P.high_mono d (by linarith)))
    (P.low_mono l (by linarith))

lemma hi_old' (h : s.Hi p X) : P.High (p-1/12) X := by
  obtain ⟨A,B,a,l,t⟩ := P.exists_cut (p-1/12) X
  obtain ⟨D,u⟩ := C.exists_susp A
  have d := P.high_shift (q := p+1/2) u a (by linarith)
  have k := (s.test.mp h).2 _ _ (t.rot u) d (P.low_mono l (by linarith))
  have hb := P.high_ext (t.rot u) (s.hi_old h) (P.high_mono d (by linarith))
  have z : IsZero B := by
    by_contra n
    have b := sign s.err (p := p-1) (P.high_mono hb (by linarith))
      (P.low_mono l (by linarith)) n
    have e := turnIm_add_one (p-1) (W B)
    rw [sub_add_cancel] at e
    linarith [k n]
  exact P.high_iso a (t.iso₁ z).some

lemma old_lo (l : P.Low (p-1/12) X) : s.Lo p X :=
  fun _ h => P.orth (s.hi_old' h) l

lemma lo_old (l : s.Lo p X) : P.Low (p+1/12) X :=
  P.low_of_orth fun _ h => l (s.old_hi' h)

lemma hi_mono (h : s.Hi q X) (le : p ≤ q) : s.Hi p X := by
  by_cases far : p + 1/6 ≤ q
  · exact s.old_hi' (P.high_mono (s.hi_old' h) (by linarith))
  refine s.test.mpr ⟨P.high_mono (s.hi_old h) (by linarith), ?_⟩
  intro B D t d l n
  have b := s.hi_ext t h (s.old_hi (P.high_mono d (by linarith)))
  have im := s.hi_pos b (P.low_mono l (by linarith)) n
  have re : 0 < turnRe q (W B) := by
    rw [← turnIm_sub_half]
    exact sign s.err (P.high_mono (s.hi_old b) (by linarith))
      (P.low_mono l (by linarith)) n
  rw [turnIm_change p q]
  refine add_pos_of_pos_of_nonneg (mul_pos ?_ im) (mul_nonneg ?_ re.le)
  · exact cos_pi_mul_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · apply Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr le))
    exact mul_le_of_le_one_right Real.pi_pos.le (by linarith)

def cuts : Cuts C where
  High := s.Hi
  Low := s.Lo
  high_iso := s.hi_iso
  low_iso := s.lo_iso
  high_susp := s.hi_susp
  low_susp := s.lo_susp
  orth h l := l h
  high_mono := s.hi_mono
  low_mono l le _ h := l (s.hi_mono h le)
  exists_cut p X := by
    obtain ⟨A,B,a,b,t⟩ := (s.c p).cut X
    exact ⟨_,_,s.high_hi a, s.low_lo b,t⟩
  bounded X := by
    obtain ⟨a,b,h,l⟩ := P.bounded X
    exact ⟨a-1,b+1,s.old_hi (P.high_mono h (by linarith)),
      s.old_lo (P.low_mono l (by linarith))⟩

lemma angles : s.cuts.HasAngles W := by
  apply s.cuts.hasAngles_of_local s.charge (δ := 1/12) (by norm_num)
  rintro x y Y xy w ⟨h,l⟩ n
  have a := s.hi_pos h (P.low_mono (s.lo_old l) (by linarith)) n
  have b := s.lo_nonpos l (P.high_mono (s.hi_old' h) (by linarith))
  obtain ⟨p,i,r⟩ := exists_onRay_of_turnIm_pos_nonpos xy a b
  exact ⟨p,i,a.trans_le ((le_abs_self _).trans (abs_turnIm_le ..)),r⟩

include s in
lemma price : ∃ Q : Price C, Q.Z = W ∧ P.Disp Q (1/12) := by
  refine ⟨s.cuts.toPrice W s.charge s.angles, rfl, ?_, ?_⟩
  · intro p X h
    exact s.old_hi' (by rwa [sub_add_cancel])
  · intro p X l
    exact s.old_lo (by rwa [add_sub_cancel_right])

end Draft

public theorem exists_small [ScoreAPI] {C : TriCat.{0}} {P : Price C} {W : C → ℂ}
    (c : P.Complete) (h : IsCharge W) (err : P.Error W (1/8)) :
    ∃ Q : Price C, Q.Z = W ∧ P.Disp Q (1/12) := by
  refine Draft.price ⟨h,err,fun p => Classical.choice ?_⟩
  apply ScoreAPI.exists_cut c _ _ (by linarith) (by linarith)
  · rintro X ⟨a,b⟩
    by_cases z : IsZero X
    · rw [h.isZero z, turnIm_zero]
    · exact (sign err (P.high_mono a (by linarith)) (P.low_mono b (by linarith)) z).le
  · intro A X B t
    dsimp
    rw [h t, turnIm_add]
  · refine ⟨1 + 1/8, fun X => ?_⟩
    rw [abs_le]
    obtain ⟨_,_⟩ := abs_le.mp (err.abs_turnIm p X)
    obtain ⟨_,_⟩ := abs_le.mp (P.abs_turnIm_le_mass p X)
    constructor <;> linarith

end OAI.NumberTheory.Langlands.Price
