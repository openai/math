module

public import OAI.NumberTheory.Langlands.WinBasic
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Ring

/-! Exact windows and length law. -/

public section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]
variable {X Y : Win C} {a b c d r s : ℝ}

omit [Abel C] in
private theorem ch_zero_of
    (hz : ∀ {a b}, b ≤ a → aid (X a b) = 0)
    (h : a ≤ c) (k : b ≤ d) (l : b ≤ c) : X.ch a b c d = 0 := by
  rw [← X.ch_trans h le_rfl le_rfl k,
    IsZeroA.eq_to (hz l) (X.ch a b c b), Mor.zero_seq]

namespace Exact

theorem isZero (h : Exact X) (l : b ≤ a) : IsZeroA (X a b) := h.zero l

/-- Disjoint intervals. -/
theorem ch_zero (hx : Exact X) (h : a ≤ c) (k : b ≤ d) (l : b ≤ c) :
    X.ch a b c d = 0 := ch_zero_of hx.zero h k l

theorem monic (hx : Exact X) (a) (k : b ≤ d) : (X.ch a b a d).Monic := by
  rcases le_total a b with h|h
  · exact (hx.cut h k).monic
  · intro x y _
    rw [(hx.isZero h).all_eq_zero x, (hx.isZero h).all_eq_zero y]

theorem epic (hx : Exact X) (h : a ≤ c) (b) : (X.ch a b c b).Epic := by
  rcases le_total c b with k|k
  · exact (hx.cut h k).epic
  · intro y
    rw [(hx.isZero k).all_eq_zero y]
    exact ⟨_, Mor.map_zero _⟩

theorem range_ch (hx : Exact X) (h : a ≤ c) (k : b ≤ d) :
    (X.ch a b c d).range = (X.ch c b c d).range := by
  rw [← X.ch_trans h le_rfl le_rfl k, (hx.epic h b).range_seq]

theorem ker_ch (hx : Exact X) (h : a ≤ c) (k : b ≤ d) :
    (X.ch a b c d).ker = (X.ch a b c b).ker := by
  rw [← X.ch_trans h le_rfl le_rfl k, (hx.monic c k).ker_seq]

theorem of_iso (hx : Exact X) (e : IsoA X Y) : Exact Y where
  zero h := (hx.isZero h).of_iso (e.symm.seg ..)
  cut h k := (hx.cut h k).of_iso (e.seg ..) (e.seg ..) (e.seg ..)
    (e.hom.seg_nat le_rfl k) (e.hom.seg_nat h le_rfl)

theorem map (hx : Exact X) {F : AF C D} (hF : F.Exact) : Exact (map F X) where
  zero h := F.map_isZero (hx.isZero h)
  cut h k := hF (hx.cut h k)

theorem reindex (hx : Exact X) (t : ℝ → ℝ) (ht : Monotone t) :
    Exact (reindex C t ht X) where
  zero h := hx.zero (ht h)
  cut h k := hx.cut (ht h) (ht k)

theorem shift (hx : Exact X) (t : ℝ) : Exact (shift C t X) := hx.reindex ..

end Exact

variable [Measured C] [Measured D]

namespace Law

theorem len_all (hx : Law X r) (a b) : Langlands.len C (X a b) = max (b - a) 0 * r := by
  rcases le_total a b with h|h
  · rw [hx.len h, max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact Length.isZero _ (hx.isZero h)

theorem len_unit (hx : Law X r) : Langlands.len C (X 0 1) = r := by
  rw [hx.len zero_le_one, sub_zero, one_mul]

theorem nonneg (hx : Law X r) : 0 ≤ r := hx.len_unit ▸ Length.nonneg _ _

theorem rk_ch (hx : Law X r) (h : a ≤ c) (k : b ≤ d) :
    (Langlands.len C).rk (X.ch a b c d) = max (b - c) 0 * r := by
  rw [← X.ch_trans h le_rfl le_rfl k, Length.rk_epic_seq _ (hx.epic h b),
    Length.rk_monic _ (hx.monic c k), hx.len_all]

theorem of_iso (hx : Law X r) (e : IsoA X Y) : Law Y r where
  toExact := hx.toExact.of_iso e
  len h := by rw [← Length.iso _ (e.seg ..), hx.len h]

theorem map (hx : Law X r) {F : AF C D} (hF : F.Scales s) :
    Law (map F X) (s * r) where
  toExact := hx.toExact.map hF.exact
  len h := by rw [seg_map, hF.len_mul, hx.len h]; ring

theorem map_one (hx : Law X r) {F : AF C D} (hF : F.Scales 1) :
    Law (Win.map F X) r := one_mul r ▸ hx.map hF

theorem shift (hx : Law X r) (t) : Law (shift C t X) r where
  toExact := hx.toExact.shift _
  len h := by rw [seg_shift, hx.len (by simpa)]; ring

/-- Numerical criterion. -/
theorem of_monic_epic
    (len : ∀ a b, Langlands.len C (X a b) = max (b - a) 0 * r)
    (monic : ∀ ⦃a b c⦄, a ≤ b → b ≤ c → (X.ch a b a c).Monic)
    (epic : ∀ ⦃a b c⦄, a ≤ b → b ≤ c → (X.ch a c b c).Epic) :
    Law X r := by
  have hz {a b} (h : b ≤ a) : aid (X a b) = 0 :=
    len_faithful C _ (by rw [len, max_eq_right (sub_nonpos.mpr h), zero_mul])
  have hl {a b} (h : a ≤ b) : Langlands.len C (X a b) = (b-a)*r := by
    rw [len, max_eq_left (sub_nonneg.mpr h)]
  refine ⟨⟨hz, fun {a b c} h k => ⟨monic h k, ?_, epic h k⟩⟩, hl⟩
  apply (len_faithful C).exact_of_rk_add
  · rw [X.ch_trans le_rfl k h le_rfl, ch_zero_of hz h k le_rfl]
  · rw [Length.rk_monic _ (monic h k), Length.rk_epic _ (epic h k),
      hl h, hl k, hl (h.trans k)]
    ring

theorem bip (hx : Law X r) (hy : Law Y s) : Law (bip X Y) (r+s) := by
  apply of_monic_epic
  · intro a b
    rw [seg_bip, Length.bip, hx.len_all, hy.len_all, mul_add]
  · exact fun _ _ _ _ k => bip.monic_map (hx.monic _ k) (hy.monic _ k)
  · exact fun _ _ _ h _ => bip.epic_map (hx.epic h _) (hy.epic h _)

end Law

end OAI.NumberTheory.Langlands.Win
