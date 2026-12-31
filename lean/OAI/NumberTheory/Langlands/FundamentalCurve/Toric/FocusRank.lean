module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickCross
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# One short list detects uniformly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}

namespace Focus
variable (F : Focus p s)

lemma patch_gap (t : Grid s) :
    gap (F.patch t) F.den ≤ gap (F.patch 1) F.den := by
  obtain ⟨e,he⟩ := F.good.slide t
  let f := (H l.f).rot t.1 ⊗ₐ e.iso.hom
  have h : f.push F.den ≤ F.den := by
    rw [Mor.push_le_iff]
    refine iSup_le (fun u => Mor.push_le_iff.mp ?_)
    rw [Sb.push_tensor, rot_grid (F.law l.f_pos), he, mul_comm u t]
    exact le_iSup (fun u : Grid s =>
      ((H l.f).pkt (.ofDyad u.1) _).tensor (F.d.x u)) (t*u)
  have k : ((H l.f).rot t.1).push ⊤ = ⊤ := by
    apply top_unique
    let L := F.law l.f_pos
    exact calc
      _ = (((H l.f).rot t.1⁻¹) ≫ₐ ((H l.f).rot t.1)).push ⊤ := by
        rw [← L.rot_mul, inv_mul_cancel, L.rot_one, Mor.aid_push]
      _ ≤ _ := by rw [Mor.seq_push]; exact Mor.push_mono _ le_top
  have j : f.push (F.patch 1) = F.patch t := by
    unfold patch band
    rw [Sb.push_tensor, he, one_mul, k]
  rw [← j]
  exact (gap_anti_right h _).trans (f.gap_push ..)

lemma lift_gap : l.f * l.gap / 2 ≤ gap (F.patch 1) F.den := by
  obtain ⟨t,h⟩ := F.good.separates
  have a := gap_sup_add_gap_inf (F.patch 1) (F.patch t) F.den F.den
  rw [sup_idem, inf_idem] at a
  have r : rk (F.patch 1 ⊔ F.patch t) = l.f * rk (F.d.x 1 ⊔ F.d.x t) := by
    unfold patch band
    rw [← Sb.tensor_sup, Sb.rk_tensor, Reg.rk_top, vr]
  rw [gap, r] at a
  change rk F.den ≤ _ at h
  linarith only [a, h, rk_mono (inf_le_right (a := F.patch 1 ⊔ F.patch t) (b := F.den)),
    F.patch_gap t, gap_nonneg (F.patch 1 ⊓ F.patch t) F.den]

def atom (i : l.Row) (t u : Grid s) : F.E.Cut :=
  F.jet u.1 ⊗ₓ F.patch ((t*u) ^ Lens.step i)

lemma row_gap (t u : Grid s) (S : Finset (Grid s)) (i : l.Row) :
    gap (F.atom i t u) (F.row t S i) ≤ gap (F.atom i 1 u) (F.row 1 S i) := by
  obtain ⟨e,h⟩ := F.good.slide (t ^ Lens.step i)
  let f := ((e.before F.V).before F.Y)
  have g (u) : f.turn (F.atom i 1 u) = F.atom i t u := by
    unfold atom patch f
    rw [Link.turn_before, Link.turn_before, Link.turn, h,
      one_mul, mul_comm t u, mul_pow]

  have j : f.turn (F.row 1 S i) = F.row t S i := by
    change f.turn (S.sup (F.atom i 1)) = S.sup (F.atom i t)
    simp only [Link.turn_finset_sup, g]
  rw [← g, ← j]
  exact f.iso.hom.gap_push ..

end Focus

def Picker.slots (p : Picker H l δ) := l.n * (p.y * l.f) / p.reserve

namespace Focus
variable (F : Focus p s)

/-- Greedy short list via maximizing rank minus cardinality penalty. -/
lemma greedy :
    ∃ S : Finset (Grid s), S.card ≤ p.slots ∧
      ∀ t u, ∑ i, gap (F.atom i t u) (F.row t S i) ≤ p.reserve := by
  classical
  have r := p.reserve_pos F.law
  let size (S : Finset (Grid s)) := ∑ i, rk (F.row 1 S i)
  obtain ⟨S,h⟩ := Finite.exists_max (fun S => size S - S.card * p.reserve)
  refine ⟨S, (le_div_iff₀ r).mpr ?_, fun t u => ?_⟩
  · have m := h ∅
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero] at m
    calc
      _ ≤ size S := sub_nonneg.mp ((Finset.sum_nonneg fun _ _ => rk_nonneg _).trans m)
      _ ≤ ∑ _ : l.Row, rk (⊤ : F.E.Cut) := Finset.sum_le_sum fun _ _ => rk_mono le_top
      _ = _ := by rw [Reg.rk_top, F.er]; simp [Lens.Row]
  · refine (Finset.sum_le_sum fun i _ => F.row_gap t u S i).trans ?_
    have m : ∑ i, gap (F.atom i 1 u) (F.row 1 S i) = size (insert u S) - size S := by
      simp only [gap_eq, atom, row, size, Finset.sup_insert, Finset.sum_sub_distrib]
    rw [m]
    have c : ((insert u S).card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le u S
    linarith only [h (insert u S), mul_le_mul_of_nonneg_right c r.le]

private lemma gap_meet {L ι : Type*} [CompleteLattice L] [Ranked L]
    (x : L) (s : Finset ι) (y : ι → L) :
    gap x (s.inf y) ≤ ∑ i ∈ s, gap x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    have g := gap_sup_add_gap_inf x x (y i) (s.inf y)
    rw [sup_idem, inf_idem] at g
    linarith only [g, ih, gap_nonneg x (y i ⊔ s.inf y)]

lemma detects : ∃ S : Finset (Grid s), S.card ≤ p.slots ∧
    ∀ t, gap ⊤ (F.reading t S) ≤ p.W * gap ⊤ F.den - p.reserve := by
  obtain ⟨S,card,h⟩ := F.greedy
  refine ⟨S,card, fun t => ?_⟩
  let x := F.jet (t⁻¹).val ⊗ₓ F.patch 1
  have g : gap x (F.core t S) ≤ p.reserve := by
    refine (gap_meet ..).trans ?_
    simpa only [atom, mul_inv_cancel, one_pow] using h t t⁻¹
  have big : 2 * p.reserve ≤ gap x F.floorCut := by
    unfold x floorCut band
    rw [gap_cross, Picker.reserve, mul_left_comm 2, show 2 * (l.f * l.gap / 4) =
      l.f * l.gap / 2 by ring]
    exact mul_le_mul (p.spin_gap (F.law p.yp) 1 (t⁻¹).val) F.lift_gap
      (div_nonneg (mul_nonneg l.f_pos.le l.diff.le) (by norm_num)) (gap_nonneg ..)
  have k := big.trans (gap_triangle x (F.core t S) F.floorCut)
  rw [gap_eq (F.core ..)] at k
  have r : gap ⊤ F.floorCut = p.W * gap ⊤ F.den := by
    rw [floorCut, band, band, cross_gap_top, ker, p.codim F.law]
  rw [← r, reading, gap_eq, top_sup_eq, gap_eq, top_sup_eq]
  linarith only [g,k]
end Focus
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
