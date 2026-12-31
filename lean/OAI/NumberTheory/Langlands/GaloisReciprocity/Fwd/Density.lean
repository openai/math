module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
public import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Scalar optics have constant density

Split across all complementary slot pairs (`SlotScalar.Split`).
This implies incidence proportional to box mass. Indeed equal masses can
be compared using common partners. Splitting a band into adjacent
equal halves shows doubling; together with partner additivity this forces
proportionality.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open Meter (Binary)

variable {L : ℝ} {A B C : Box L}

/-- Enlarge by age. -/
theorem enlarge_mass (C : Box L) {m} (hm : C.mass ≤ m) :
    ∃ D : Box L, D.mass = m ∧ C ≤ D ∧ D.band = C.band :=
  ⟨boxOn C.band m (C.mass_pos.trans_le hm), boxOn_mass ..,
    ⟨le_rfl, (le_div_iff₀ C.band.len_pos).mpr hm⟩, rfl⟩

theorem exists_doubled (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    ∃ A B C : Box L, Apart B C ∧ B ≤ A ∧ C ≤ A ∧
      B.mass = m ∧ C.mass = m ∧ A.mass = m + m := by
  let I : FBand L := ⟨0,L,hL,(sub_zero L).le⟩
  let J : FBand L := ⟨0,L/2,half_pos hL,by linarith⟩
  let K : FBand L := ⟨L/2,L,half_lt_self hL,by linarith⟩
  let A := boxOn I _ (add_pos hm hm)
  have hhalf (J : FBand L) (he : J.len = I.len / 2) : (A.withBand J).mass = m := by
    have he' : A.age * I.len = m + m := boxOn_mass ..
    rw [Box.mass, Box.withBand_age, Box.withBand_band, he, ← mul_div_assoc, he']
    ring
  exact ⟨A, A.withBand J, A.withBand K, Apart.of_le le_rfl,
    ⟨⟨le_rfl, (half_lt_self hL).le⟩, le_rfl⟩, ⟨⟨(half_pos hL).le,le_rfl⟩, le_rfl⟩,
    hhalf J (by simp [I,J,FBand.len]), hhalf K (by dsimp [I,K,FBand.len]; ring), boxOn_mass ..⟩

namespace SlotScalar

variable {R : Arith} {P : PrimePlaces R} {U : Set Nat.Primes}
    {t : SlotScalar R L} (v : t.Valid P U)

theorem Split.binary {I} (h : t.Split I) (hp : Partners t.width B C) :
    Binary (t.slot B) (t.slot C) I := h hp

include v

theorem Valid.partners_isCompl (hp : Partners t.width B C) :
    IsCompl (t.slot B) (t.slot C) :=
  ⟨v.partners_disjoint hp, codisjoint_iff.mpr (v.partners_top hp)⟩

theorem Valid.slot_full (ha : A.mass = t.width) : t.slot A = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [v.rk_top, v.rk_slot ha.le, ha]

theorem Valid.slot_add (ha : A.mass ≤ t.width) (hb : B ≤ A) (hc : C ≤ A)
    (hd : Apart B C) (hm : A.mass = B.mass + C.mass) :
    t.slot B ⊔ t.slot C = t.slot A := by
  apply eq_of_le_of_rk_ge (sup_le (v.mono hb ha) (v.mono hc ha))
  have h := rk_sup_add_rk_inf (t.slot B) (t.slot C)
  rw [(v.apart_disjoint hd (hm.ge.trans ha)).eq_bot, Sb.rk_bot, add_zero,
    v.rk_slot ((mass_mono hb).trans ha), v.rk_slot ((mass_mono hc).trans ha),
    ← mul_add, ← hm, ← v.rk_slot ha] at h
  exact h.ge

namespace Split

variable {I : t.base.Cut} (h : t.Split I)
include h

theorem partner_sum (hp : Partners t.width B C) :
    rk (I ⊓ t.slot B) + rk (I ⊓ t.slot C) = rk I := by
  rw [← rk_sup_add_rk_inf, h hp,
    ((v.partners_disjoint hp).mono inf_le_right inf_le_right).eq_bot, Sb.rk_bot, add_zero]

theorem mass_eq (hb : B.mass < t.width) (he : B.mass = C.mass) :
    rk (I ⊓ t.slot B) = rk (I ⊓ t.slot C) := by
  obtain ⟨A,h₁,h₂⟩ := common_partner hb he
  exact add_right_cancel ((h.partner_sum v h₁).trans (h.partner_sum v h₂).symm)

/-- Incidence with an optic splits across a partition into slots. -/
theorem inf_slot_add (ha : A.mass ≤ t.width) (hb : B ≤ A) (hc : C ≤ A)
    (hd : Apart B C) (hm : A.mass = B.mass + C.mass) :
    I ⊓ t.slot B ⊔ (I ⊓ t.slot C) = I ⊓ t.slot A := by
  have hcm : C.mass ≤ t.width - B.mass := by linarith
  obtain ⟨D,hdm,hle,he⟩ := enlarge_mass C hcm
  have hp : Partners t.width B D :=
    ⟨by rwa [Apart, he], by rw [hdm, add_sub_cancel]⟩
  have hle' := v.mono hle hp.right_lt.le
  have he' := v.slot_add ha hb hc hd hm
  have hc' : t.slot A ⊓ t.slot D = t.slot C := by
    rw [← he', sup_comm]
    exact Binary.sup_inf_cancel (v.partners_disjoint hp.symm) hle' le_rfl
  have hab : Binary (t.slot B) (t.slot D) (t.slot A) := by
    rw [← he']
    exact (Binary.of_le_left le_rfl).sup (Binary.of_le_right hle')
  have hh := (h.binary hp).inf hab (v.partners_isCompl hp)
  rwa [Binary, inf_assoc, inf_eq_right.mpr (v.mono hb ha), inf_assoc, hc'] at hh

theorem rank_add (ha : A.mass ≤ t.width) (hb : B ≤ A) (hc : C ≤ A)
    (hd : Apart B C) (hm : A.mass = B.mass + C.mass) :
    rk (I ⊓ t.slot B) + rk (I ⊓ t.slot C) = rk (I ⊓ t.slot A) := by
  rw [← rk_sup_add_rk_inf, h.inf_slot_add v ha hb hc hd hm,
    ((v.apart_disjoint hd (hm.ge.trans ha)).mono inf_le_right inf_le_right).eq_bot,
    Sb.rk_bot, add_zero]

theorem density (hb : B.mass ≤ t.width) :
    rk (I ⊓ t.slot B) = B.mass * (rk I / t.width) := by
  let d := rk I / t.width
  have he : t.width * d = rk I := mul_div_cancel₀ _ v.width_pos.ne'
  have hr (V : t.base.Cut) : 0 ≤ rk V := (Sb.rk_bot _).symm.le.trans (rk_mono bot_le)
  have hd : 0 ≤ d := div_nonneg (hr I) v.width_pos.le
  let e (B : Box L) := rk (I ⊓ t.slot B) - B.mass * d
  let S := (fun B => |e B|) '' {B | B.mass ≤ t.width}
  have hS : BddAbove S := by
    refine ⟨rk I, ?_⟩
    rintro _ ⟨C,(hc : C.mass ≤ t.width),rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (mul_nonneg C.mass_pos.le hd)).trans (rk_mono inf_le_left),
        (sub_le_self _ (hr _)).trans ((mul_le_mul_of_nonneg_right hc hd).trans he.le)⟩
  have hle (B : Box L) (hb : B.mass ≤ t.width) : |e B| ≤ sSup S :=
    le_csSup hS ⟨B,hb,rfl⟩
  have hsmall (B : Box L) (hb : B.mass ≤ t.width / 2) : |e B| ≤ sSup S / 2 := by
    obtain ⟨A,C,D,hcd,hc,hd,hec,hed,hea⟩ := exists_doubled v.bw B.mass_pos
    have ha : A.mass ≤ t.width := by rw [hea]; linarith
    have hrank := h.rank_add v ha hc hd hcd (by rw [hec,hed,hea])
    have hb' := hb.trans_lt (half_lt_self v.width_pos)
    rw [← h.mass_eq v hb' hec.symm, ← h.mass_eq v hb' hed.symm] at hrank
    have hdouble : e A = e B * 2 := by
      unfold e
      rw [← hrank, hea]
      ring
    apply (le_div_iff₀ zero_lt_two).mpr
    simpa only [hdouble, abs_mul, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
      using hle A ha
  have hhalf : sSup S ≤ sSup S / 2 := by
    refine csSup_le ⟨_,B,hb,rfl⟩ ?_
    rintro _ ⟨A,(ha : A.mass ≤ t.width),rfl⟩
    change |e A| ≤ _
    rcases ha.eq_or_lt with ha | ha
    · rw [show e A = 0 by simp only [e, v.slot_full ha, inf_top_eq, ha, he, sub_self], abs_zero]
      exact div_nonneg ((abs_nonneg _).trans (hle B hb)) zero_lt_two.le
    rcases le_total A.mass (t.width / 2) with ha' | ha'
    · exact hsmall A ha'
    obtain ⟨C,hc⟩ := exists_partner ha
    have ee : e A + e C = 0 := by
      unfold e
      rw [sub_add_sub_comm, h.partner_sum v hc, ← add_mul, hc.2, he, sub_self]
    rw [eq_neg_of_add_eq_zero_left ee, abs_neg]
    exact hsmall C (by linarith [hc.2])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hle B hb).trans (by linarith)))

end Split
end SlotScalar
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
