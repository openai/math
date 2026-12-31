module

public import OAI.NumberTheory.Langlands.Recording.FlexExtension
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Catalytic almost-comparison

The strings `X^j Y^(n-j)` form a catalyst `B` so that `X•B` and
`Y•B` line up except for the endpoints. This gives approximate
embedding from whichever side has smaller length.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Catalyst

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C]
  {X Y M B P Q Z : C}

def base (X : C) : IsoA (X ⊗ₒ tUnit C) (bip X 0) :=
  (tRUnit X).trans
    ⟨bip.inl,bip.fst,by simp, by
      apply bip.ext_in <;> simp
      exact ((IsZeroA.zero C).eq_to _).symm⟩

def prep (e : IsoA (Z ⊗ₒ B) (bip P M)) (X Q : C) :
    IsoA (Z ⊗ₒ bip (B ⊗ₒ X) Q) (bip (bip (P ⊗ₒ X) (M ⊗ₒ X)) (Z ⊗ₒ Q)) :=
  ((tLeft Z).bipIso ..).trans (bip.iso
    ((tAssoc ..).symm.trans ((e.tensor (.refl _)).trans ((tRight X).bipIso ..)))
    (.refl _))

def stepX (e : IsoA (X ⊗ₒ B) (bip P M)) (Q : C) :
    IsoA (X ⊗ₒ bip (B ⊗ₒ X) Q) (bip (P ⊗ₒ X) (bip (M ⊗ₒ X) (Q ⊗ₒ X))) :=
  (prep e X Q).trans ((bip.iso (.refl _) (tBraid ..)).trans (bip.assoc ..))

def stepY (e : IsoA (Y ⊗ₒ B) (bip Q M)) (X : C) :
    IsoA (Y ⊗ₒ bip (B ⊗ₒ X) Q) (bip (Y ⊗ₒ Q) (bip (M ⊗ₒ X) (Q ⊗ₒ X))) :=
  (prep e X Q).trans ((bip.swap ..).trans (bip.iso (.refl _) (bip.swap ..)))

variable [Abel C] [Measured C] [TensorMeasured C]

lemma strings (X Y : C) (n : ℕ) :
    ∃ (B P Q M : C), Nonempty (IsoA (X ⊗ₒ B) (bip P M)) ∧
      Nonempty (IsoA (Y ⊗ₒ B) (bip Q M)) ∧
      len C P = (len C X)^(n+1) ∧ len C Q = (len C Y)^(n+1) ∧
      (n+1 : ℝ) * min (len C X) (len C Y) ^ n ≤ len C B := by
  induction n with
  | zero =>
    exact ⟨_,_,_,_,⟨base X⟩,⟨base Y⟩, by simp⟩
  | succ n ih =>
    obtain ⟨B,P,Q,M,⟨e⟩,⟨f⟩,hp,hq,h⟩ := ih
    refine ⟨_,_,_,_,⟨stepX e Q⟩,⟨stepY f X⟩, ?_, ?_, ?_⟩
    · rw [len_tObj,hp,pow_succ _ (n+1)]
    · rw [len_tObj,hq,pow_succ' _ (n+1)]
    · rw [Nat.cast_succ, add_mul, one_mul, Length.bip, len_tObj, hq]
      have hm := le_min ((len C).nonneg X) ((len C).nonneg Y)
      refine add_le_add ?_ (pow_le_pow_left₀ hm (min_le_right ..) _)
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul h (min_le_left ..) hm ((len C).nonneg B)

lemma rough (X Y : C) (n : ℕ) :
    ∃ (B : C) (i : Mor (X ⊗ₒ B) (Y ⊗ₒ B)), 0 < len C B ∧
      min (len C X) (len C Y) * (1 - 1 / ((n : ℝ) + 1)) * len C B ≤ (len C).rk i := by
  set m := min (len C X) (len C Y)
  rcases (le_min ((len C).nonneg X) ((len C).nonneg Y)).eq_or_lt with h|h
  · exact ⟨tUnit C,0,by simp, by simp [m,← h]⟩
  change 0 < m at h
  obtain ⟨B,P,Q,M,⟨e⟩,⟨f⟩,hp,hq,hb⟩ := strings X Y n
  change _ * m ^ n ≤ _ at hb
  have hi : m * len C B = m ^ (n+1) + len C M := by
    rcases min_choice (len C X) (len C Y) with hx|hy
    · simpa only [m,hx,len_tObj,Length.bip,hp] using (len C).iso e
    · simpa only [m,hy,len_tObj,Length.bip,hq] using (len C).iso f
  let i := e.hom ≫ₐ bip.snd ≫ₐ bip.inr ≫ₐ f.inv
  refine ⟨B,i,lt_of_lt_of_le (by positivity) hb, le_trans ?_ (b := len C M) ?_⟩
  · have hd : m ^ (n+1) ≤ m * (1 / ((n : ℝ) + 1)) * len C B := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
      exact le_of_eq (by field_simp; ring)
    linarith
  · have he : (bip.inr ≫ₐ e.inv) ≫ₐ i ≫ₐ f.hom ≫ₐ bip.snd = aid M := by simp [i]
    rw [← (len C).rk_aid, ← he]
    exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)

lemma power (X : C) (n : ℕ) : ∃ T : C, len C T = len C X ^ n := by
  induction n with
  | zero => exact ⟨tUnit C,by simp⟩
  | succ n ih =>
    obtain ⟨T,e⟩ := ih
    exact ⟨T ⊗ₒ X,by rw [len_tObj,e,pow_succ]⟩

lemma adjust (h : SmallBattery C) {b : ℝ} (hb : 0 < b) :
    ∃ T : C, b * len C T ∈ Set.Icc 1 2 := by
  obtain ⟨X,hx,hx'⟩ := h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hb) hx'
  obtain ⟨T,hT⟩ := power X n
  rw [← hT,lt_div_iff₀' hb] at hn
  have hp : 0 < b * len C T := by rw [hT]; positivity
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hn.le) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨D,hD⟩ := power (bip (tUnit C) (tUnit C)) (m+1)
  refine ⟨T ⊗ₒ D,?_⟩
  rw [len_tObj,← mul_assoc,hD,Length.bip,len_tUnit,one_add_one_eq_two]
  refine ⟨((div_lt_iff₀' hp).mp hm').le,?_⟩
  rw [pow_succ,← mul_assoc]
  linarith [(le_div_iff₀' hp).mp hm]

public lemma approximate (h : SmallBattery C) (X Y : C) (n : ℕ) :
    ∃ (B : C) (i : Mor (X ⊗ₒ B) (Y ⊗ₒ B)), len C B ∈ Set.Icc 1 2 ∧
      min (len C X) (len C Y) * (1 - 1 / ((n : ℝ) + 1)) * len C B ≤ (len C).rk i := by
  obtain ⟨B,i,hb,hi⟩ := rough X Y n
  obtain ⟨T,hT⟩ := adjust h hb
  refine ⟨B ⊗ₒ T,(tAssoc ..).inv ≫ₐ (tRight T).map i ≫ₐ (tAssoc ..).hom,
    by rwa [len_tObj],?_⟩
  rw [len_tObj, Length.rk_epic_seq _ (IsoA.inv_epic _),
    Length.rk_seq_monic _ _ (IsoA.hom_monic _), (tRight_scales T).rk_mul,
    ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hi ((len C).nonneg T)).trans_eq (mul_comm ..)

end OAI.NumberTheory.Langlands.Recording.Catalyst
