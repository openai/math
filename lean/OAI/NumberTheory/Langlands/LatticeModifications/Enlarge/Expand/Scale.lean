module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Split
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Automatic exactness and length preservation

With source as in the soundness criterion of Split:
if a tensor functor does not kill any of the given batteries,
it is exact (test on sequences known to split after adding a battery) and
length-preserving (given all lengths and matching after batteries).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open CategoryTheory.Langlands

open scoped Ac

variable {N L : Ac.{0}}
  [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {S : Store} {B : ChartBook S} {K : PackOn B N} (F : TFun N L)

theorem exact_of_splits (s : Splits K) (h : ∀ i, 0 < len L (F (K.bat i))) :
    F.toAF.Exact := by
  intro X Y Z f g hs
  obtain ⟨i, e⟩ := s g hs.epic
  let b := K.bat i
  let t : AI (F.toAF.seq (tLeft (F b))) ((tLeft b).seq F.toAF) :=
    ⟨F.mul b, fun a => F.mul_nat_left b a⟩
  have m := ((tLeft_scales b).exact hs).map_of_split e F.toAF
  exact ((tLeft_scales _).faithful (h i)).of_map_shortExact
    (m.of_iso _ _ _ (t.symm.natural f) (t.symm.natural g))

private theorem compare {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ n m : ℕ, n * x < m ∧ (m : ℝ) < n * y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)⁻¹
  obtain ⟨z, h₁, h₂⟩ := exists_div_btwn h hn
  have hn := ((inv_pos.mpr (sub_pos.mpr h)).trans hn)
  rw [lt_div_iff₀' hn] at h₁
  rw [div_lt_iff₀' hn] at h₂
  have hz : 0 ≤ z := by exact_mod_cast (mul_nonneg hn.le hx).trans h₁.le
  have zm : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
  exact ⟨n, z.toNat, zm.symm ▸ h₁, zm.symm ▸ h₂⟩

/-- Compare lengths by rational bounds. For monotonicity, pad to compare
equal lengths, when we can match after battery amplification. -/
theorem len_of_matches [AllLengths N] (m : Matches K) (h : ∀ i, 0 < len L (F (K.bat i)))
    (X) : len L (F X) = len N X := by
  have add (A D) : len L (F (bip A D)) = len L (F A) + len L (F D) := by
    rw [(len L).iso (F.bipIso ..), Length.bip]
  have unit : len L (F (tUnit N)) = 1 := ((len L).iso F.unit.symm).trans (len_tUnit L)
  have mono {A D} (h' : len N A ≤ len N D) : len L (F A) ≤ len L (F D) := by
    obtain ⟨E, he⟩ := AllLengths.exists_len (C := N) _ (sub_nonneg.mpr h')
    obtain ⟨i, ⟨e⟩⟩ := m (show len N (bip A E) = len N D by rw [Length.bip, he, add_sub_cancel])
    have r := (len L).iso ((F.mul ..).trans ((F.iso e).trans (F.mul ..).symm))
    rw [len_tObj, len_tObj, add] at r
    exact (le_add_of_nonneg_right ((len L).nonneg _)).trans
      (mul_left_cancel₀ (h i).ne' r).le
  have mul (n : ℕ) (A) :
      ∃ D, len N D = n * len N A ∧ len L (F D) = n * len L (F A) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact ⟨0, (len N).isZero (.zero N), (len L).isZero (F.map_isZero (.zero N))⟩
    | succ n ih =>
      obtain ⟨D, a, b⟩ := ih
      refine ⟨bip D A, ?_⟩
      simp only [Length.bip, a, add, b, Nat.cast_succ, add_mul, one_mul, and_self]
  have comp (A D) (n k : ℕ) (h : n * len N A ≤ k * len N D) :
      n * len L (F A) ≤ k * len L (F D) := by
    obtain ⟨a, x, y⟩ := mul n A
    obtain ⟨d, u, v⟩ := mul k D
    rw [← y, ← v]
    exact mono (by rwa [x, u])
  apply le_antisymm <;> apply le_of_not_gt <;> intro c <;>
    obtain ⟨n, k, x, y⟩ := compare ((len _).nonneg _) c
  · have q := comp X (tUnit N) n k
    rw [len_tUnit, unit, mul_one] at q
    exact y.not_ge (q x.le)
  · have q := comp (tUnit N) X k n
    rw [len_tUnit, unit, mul_one] at q
    exact x.not_ge (q y.le)

namespace Amplified

variable (U : Amplified K) [U.w.Sound]

include U in
theorem scales_of_pos (h : ∀ i, 0 < len L (F (K.bat i))) : F.toAF.Scales 1 := by
  have := U.allLengths
  exact AF.scales_one_iff.mpr ⟨exact_of_splits F U.splits_sound h,
    len_of_matches F U.matches_sound h⟩

include U in
theorem scales_of_faithful (h : F.toAF.Faithful) : F.toAF.Scales 1 := by
  apply U.scales_of_pos
  intro i
  refine lt_of_le_of_ne ((len L).nonneg _) (fun e => ?_)
  have k := (len N).isZero (h.of_map_isZero (len_faithful L _ e.symm))
  exact one_ne_zero ((U.small i).symm.trans k)

include U in
theorem scales_of_transport {T : Store} {D : ChartBook T} {J : PackOn D L}
    {ρ : S.Hom T} {p : B.Morphism D ρ} (h : J.Small (len L))
    (c : K.Transport J p F) : F.toAF.Scales 1 :=
  U.scales_of_pos F (fun i => by rw [← (len L).iso (c.bat i), h]; exact zero_lt_one)

end Amplified

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
