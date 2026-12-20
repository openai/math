module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Part

public section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA

variable {G : Scale} {A : Arena G} {V : A.Obj} {S : Set V.Aut}

theorem scale_collapse (L : Loss V) (a : G.R) {b : G.R} (hb : 0 ≤ b) :
    a • b • L = (a*b) • L := by
  ext; rw [smul_apply,smul_apply,smul_apply,max_eq_left hb,← mul_assoc]
  congr 1; cash

theorem scale_id (L : Loss V) : (1 : G.R) • L = L := by
  ext; rw [smul_apply]; cash

theorem scale_null (L : Loss V) : (0 : G.R) • L = 0 := by
  ext; rw [smul_apply,zero_apply]; cash

theorem scale_add_loss (a : G.R) (L M : Loss V) : a • (L+M) = a • L + a • M := by
  ext; simp only [add_apply,smul_apply,mul_add]

theorem scale_combo {a b : G.R} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : Loss V) :
    (a+b) • L = a • L + b • L := by
  ext; simp only [add_apply,smul_apply]; cash

variable {a b c : G.R} {L M N : Loss V}

theorem Part.stretch (h : Part S (b • L) M) (a : G.R) (p : 0 ≤ b) :
    Part S ((a*b) • L) (a • M) :=
  scale_collapse L a p ▸ h.smul a

theorem Mute.frac (h : Mute S L) (p : a ≤ 1) : Part S (a • L) L := by
  have r := h.refl.smul_le p
  rwa [scale_id] at r

theorem Part.cut (h : Part S (b • L) M) (p : a ≤ b) : Part S (a • L) M := by
  rcases le_or_gt b 0 with q|q
  · have : a • L = 0 := by ext; rw [smul_apply,zero_apply]; cash
    rw [this]
    exact h.big.part_zero
  have r := (h.small.frac (a := a/b) ((div_le_one q).mpr p)).trans h
  rwa [scale_collapse _ _ q.le,div_mul_cancel₀ _ q.ne'] at r

theorem Part.combine
    (h : Part S (a • L) M) (k : Part S (b • M) N)
    (ha : 0 ≤ a) (r : c ≤ b*a) :
    Part S (c • L) N :=
  ((h.stretch _ ha).cut r).trans k

theorem Part.weaken (h : Part S (a • L) M)
    (ha : 0 ≤ a) (r : c ≤ b*a) : Part S (c • L) (b • M) :=
  (h.stretch _ ha).cut r

end OAI.NumberTheory.RankCircuits.Arena.Loss
