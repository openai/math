module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PatchLaws
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Patch.PatchFill
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWedge
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Patch laws on stacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real (exp)

namespace Skin

open Patch

variable {G : Type} {R : Type*} [Lattice R] [Ranked R] {S : Skin G R}
  {P : PhaseData G} {a B w u b c T : ℝ} {j : ℕ} {X Y Z : Stack G}

/-- Per-label order chosen to give total order `b`. -/
private def sheet (X : Stack G) (b : ℝ) : StepProfile G :=
  X.band.profile (X.ord b)

private lemma own (h : X.Valid P a) (w : ℝ) : sheet X (X.total w) = X.band.profile w := by
  rw [sheet, h.ord_total]

private lemma piece (h : X.Valid P a) (hb : 0 ≤ b) {t}
    (e : t * b = X.total w) : (sheet X b).scale t = X.band.profile w := by
  rw [← own h w, ← e, sheet, ← Band.profile_mul _ (X.ord_nonneg hb), sheet,
    Stack.ord, Stack.ord, mul_div_assoc]

open Classical in
private lemma raw (h : X.Valid P a) (hb : 0 ≤ b) {k} (hk : k ∈ X.labels) (s r) :
    P.raw (sheet X b) s r =
      if s ∈ Set.Ico X.l X.r ∧ P.row k = r then b else 0 := by
  rw [sheet, h.raw (X.ord_nonneg hb) hk, h.total_ord]

private lemma labels {s k} (h : sheet X b s k ≠ 0) : k ∈ X.labels := by
  have : (s,k) ∈ X.band := X.band.support_profile_le _ h
  exact (X.mem_band.mp this).2

private lemma tame (v : P.Valid) : 0 ≤ P.L / P.e :=
  div_nonneg v.L_pos.le (Nat.cast_nonneg _)

private lemma end_le (ha : a ≤ P.L) (h : X.Valid P a) : X.r ≤ X.l + P.L := by
  linarith [h.short]

private lemma veil (ha : a ≤ P.L) (h : X.Valid P a) (hb : 0 ≤ b) :
    P.Veil X.l b (sheet X b) := by
  refine ⟨hb, (X.support _).trans (fun _ hs => ⟨hs.1, hs.2.trans_le (end_le ha h)⟩), ?_⟩
  intro s r
  obtain ⟨k, hk⟩ := h.labels
  rw [raw h hb hk]
  split <;> simp

private lemma basic (v : P.Valid) (ha : a ≤ P.L)
    (hx : X.Valid P a) (hy : Y.Valid P a) (s : X.Shift P j Y) (hb : 0 ≤ b) :
    P.Cluster X.l j b (P.L / P.e) (sheet X b) (sheet Y b) := by
  have hl : Y.l = X.l + j * P.L := by simpa using s.l
  have hr : Y.r = X.r + j * P.L := by simpa using s.r
  refine ⟨veil ha hx hb, hl ▸ veil ha hy hb, ?_, tame v, ?_⟩
  · obtain ⟨m, hm⟩ := hx.labels
    obtain ⟨n, hn⟩ := hy.labels
    intro t r
    rw [raw hx hb hm, raw hy hb hn, hl, hr, s.row hm hn]
    classical
    simp
  · intro t k l _ _ e
    rcases j with _|j
    · by_cases ne : k = l
      · exact .inl ⟨rfl, ne⟩
      right
      simpa [PhaseData.cross] using v.contact_lower ne (by simpa using e.symm)
    · simp [PhaseData.cross]

def Stocked (P : PhaseData G) : Prop :=
  ∀ g h, g ≠ h → P.row g = P.row h → Stock P 0 (P.contact g h)

private lemma split_pair (v : P.Valid) (ha : a ≤ P.L) (stock : Stocked P)
    (hx : X.Valid P a) (s : X.Split P c Y Z) (hb : 0 ≤ b) :
    P.Cluster Y.l 0 b c (sheet Y b) (sheet Z b) ∧
    P.Exact 0 c (sheet Y b) (sheet Z b) ∧ Stock P 0 c := by
  have hy := s.valid_left hx
  have hz := s.valid_right hx
  have ne : ∀ k ∈ Y.labels, ∀ l ∈ Z.labels, k ≠ l :=
    fun _ hk _ hl h => Finset.disjoint_left.mp s.disjoint hk (h.symm ▸ hl)
  have he : P.Exact 0 c (sheet Y b) (sheet Z b) := by
    intro t k l hk hl _
    refine ⟨fun _ => ne k (labels hk) l (labels hl), ?_⟩
    simpa [PhaseData.cross] using s.contact (labels hk) (labels hl)
  have h := basic (j := 0) v ha hy hz (by simpa using s.shift hx) hb
  obtain ⟨k, hk⟩ := hy.labels
  obtain ⟨l, hl⟩ := hz.labels
  obtain rfl := s.contact hk hl
  exact ⟨⟨h.left, h.right, h.equal, v.contact_nonneg ..,
      fun _ _ _ h₁ h₂ e => .inr (he h₁ h₂ e).2.ge⟩,
    he, stock k l (ne k hk l hl) (hx.row (s.left.labels hk) (s.right.labels hl))⟩

private lemma fractions (s : X.Split P c Y Z) (hw : 0 ≤ w) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * X.total w = Y.total w ∧
      (1 - t) * X.total w = Z.total w := by
  have := s.total w
  have le : Y.total w ≤ X.total w := by linarith [Z.total_nonneg hw]
  obtain ⟨t, ht, e⟩ := portion (Y.total_nonneg hw) le
  exact ⟨t, ht, e, by rw [sub_mul, one_mul, e]; linarith⟩

namespace Good

variable (g : S.Good P B) (v : P.Valid) (ha : a ≤ P.L)
include g v ha

private lemma critical_eq_sheet (hw : 0 ≤ w) (hx : X.Valid P a) (hy : Y.Valid P a)
    (s : X.Shift P 0 Y) (fit : X.total w ≤ B) :
    S.critical P w X =
      S.bend (sheet Y (X.total w)) (X.total w * (P.L / P.e)) := by
  have h := basic (j := 0) v ha hx hy (by simpa using s) (X.total_nonneg hw)
  simpa [own hx, critical] using g.cluster h fit

lemma critical_shift (hw : 0 ≤ w) (hx : X.Valid P a) (hy : Y.Valid P a)
    (s : X.Shift P 0 Y) (e : X.total w = Y.total u) (fit : X.total w ≤ B) :
    S.critical P w X = S.critical P u Y := by
  rw [g.critical_eq_sheet v ha hw hx hy s fit, e, own hy]
  rfl

private lemma critical_fan (hw : 0 ≤ w) (hx : X.Valid P a) (fit : X.total w ≤ B) :
    Fan S (X.band.profile w) (X.total w * (P.L / P.e)) X.l X.r := by
  have hb := X.total_nonneg hw
  have hx' := veil ha hx hb
  rw [own hx] at hx'
  exact g.fan hx' fit hx.lt.le (end_le ha hx) (X.support w) (mul_nonneg hb (tame v))

lemma sits_inside (hw : 0 ≤ w) (hx : X.Valid P a)
    (fit : X.total w ≤ B) (room : X.alt P w X.r ≤ T) :
    S.rect (X.band.profile w) 0 ≤ S.critical P w X ∧
    S.critical P w X ≤ S.rect (X.band.profile w) T := by
  have f := g.critical_fan v ha hw hx fit
  exact ⟨by simpa [critical] using f.lower (t := 1) ⟨zero_le_one, le_rfl⟩, f.inside room⟩

lemma sandwich (hw : 0 ≤ w) (hx : X.Valid P a)
    (fit : X.total w ≤ B) (room : X.alt P w X.r ≤ T) {s} (hs : s ∈ Set.Icc 0 1) :
    S.rect (X.band.profile (s*w)) ((1-s) * X.alt P w X.l) ≤ S.critical P w X ∧
    S.critical P w X ≤
      S.rect (X.band.profile (s*w)) T ⊔ S.cap ((1-s) * X.alt P w X.r) := by
  have f := g.critical_fan v ha hw hx fit
  rw [Band.profile_mul _ hw]
  exact ⟨f.lower hs, f.upper room hs⟩

lemma coincide (hw : 0 ≤ w) (hu : 0 ≤ u) (hx : X.Valid P a) (hy : Y.Valid P a)
    {i} (s : X.Shift P i Y) (hwu : X.total w ≤ Y.total u) (fit : Y.total u ≤ B)
    (hT : 0 ≤ T)
    (depth : T ≤ (Y.total u - X.total w) * (P.L / P.e) * exp (min X.l Y.l)) :
    S.rect (X.band.profile w) T ≤ S.rect (Y.band.profile u) T := by
  obtain ⟨t, ht, e⟩ := portion (X.total_nonneg hw) hwu
  have hb := Y.total_nonneg hu
  rw [← piece hx hb e, ← own hy u]
  have d (l : ℝ) (hl : min X.l Y.l ≤ l) :
      T ≤ (1-t) * (Y.total u * (P.L / P.e) * exp l) := by
    rw [← mul_assoc, ← mul_assoc, sub_mul, one_mul, e]
    exact depth.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl)
      (mul_nonneg (sub_nonneg.mpr hwu) (tame v)))
  rcases le_total 0 i with hi|hi
  · have h := basic (j := i.toNat) v ha hx hy (by rw [Int.toNat_of_nonneg hi]; exact s) hb
    exact (g.cross v.L_pos h fit ht hT (d _ (min_le_left ..))).1
  · have h := basic (j := (-i).toNat) v ha hy hx
      (by rw [Int.toNat_of_nonneg (neg_nonneg.mpr hi)]; exact s.symm) hb
    exact (g.cross v.L_pos h fit ht hT (d _ (min_le_right ..))).2

variable [Finite G] (stock : Stocked P)
include stock

lemma split_tame (hw : 0 ≤ w) (hx : X.Valid P a)
    (fit : X.total w ≤ B) (s : X.Split P (P.L / P.e) Y Z) (room : X.alt P w X.r ≤ T) :
    (S.critical P w X ⊔ S.rect (Y.band.profile w) T) ⊓
      (S.critical P w X ⊔ S.rect (Z.band.profile w) T) = S.critical P w X := by
  have hb := X.total_nonneg hw
  have hy := s.valid_left hx
  have hz := s.valid_right hx
  obtain ⟨t, ht, e₁, e₂⟩ := fractions s hw
  rw [← piece hy hb e₁, ← piece hz hb e₂,
    g.critical_eq_sheet v ha hw hx hy (s.left.shift hx) fit]
  obtain ⟨h, he, hs⟩ := split_pair v ha stock hx s hb
  refine (g.sew v.L_pos h fit he hs ht ?_ room).1
  rw [← s.left.r]
  refine ⟨hy.lt.le, end_le ha hy, Y.support _, ?_⟩
  simp only [Nat.cast_zero, zero_mul, add_zero, s.left.l, s.left.r]
  rw [← s.right.l, ← s.right.r]
  exact Z.support _

lemma defect [Nonempty G] (hw : 0 ≤ w) (hx : X.Valid P a)
    (fit : X.total w ≤ B) (s : X.Split P c Y Z) (hT : 0 ≤ T) :
    S.area (S.rect (Y.band.profile w) T ⊓ S.rect (Z.band.profile w) T) ≤
      Nat.card G * mass w Y.band * Z.total w * c * exp X.r := by
  have hb := X.total_nonneg hw
  have hy := s.valid_left hx
  have hz := s.valid_right hx
  obtain ⟨t, ht, e₁, e₂⟩ := fractions s hw
  obtain ⟨h, he, hs⟩ := split_pair v ha stock hx s hb
  rw [← piece hy hb e₁, ← piece hz hb e₂]
  apply (g.overlap v.L_pos h fit he hs ht hT).trans
  have n : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have m : (Y.band.profile w).mass = Nat.card G * mass w Y.band := by
    rw [Band.mass_profile, max_eq_left hw, mass, ← mul_div_assoc, mul_div_cancel₀ _ n]
  calc
    _ = (Y.band.profile w).cost * (Z.total w * c) := by
      rw [← piece hy hb e₁, StepProfile.cost_scale, max_eq_left ht.1, ← e₂]
      ring
    _ ≤ ((Y.band.profile w).mass * exp Y.r) * (Z.total w * c) :=
      mul_le_mul_of_nonneg_right (StepProfile.cost_le (Y.support w))
        (mul_nonneg (Z.total_nonneg hw) h.nonneg)
    _ = _ := by rw [m, s.left.r]; ring

end Good
end Skin
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
