module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
public import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Operations with splitting
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Split

open MeasureTheory

variable {S : Static} {ι : Type*} [Fintype ι]
  {X : Screen S} {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {wt : ι → ℝ}
  (s : Split X Y p wt) {A B : Alphabet}

include s

section

variable (x y : X.Cut A)

theorem gap_eq : gap x y = ∑ i, wt i * gap ((p i).cut x) ((p i).cut y) := by
  rw [gap, s.rk_eq, s.rk_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(s.exact i).inf, ← mul_sub]
  rfl

theorem rdist_eq : rdist x y = ∑ i, wt i * rdist ((p i).cut x) ((p i).cut y) := by
  simp_rw [rdist, mul_add, Finset.sum_add_distrib, ← s.gap_eq]

end

section

variable (F G : X.Flag A)

theorem pairLaw_eq :
    F.pairLaw G = ∑ i, s.mass i • ((p i).flag F).pairLaw ((p i).flag G) := by
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun a b => ?_⟩
  rw [real_sum, s.rk_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [(s.exact i).inf, Score.pairLaw_real_Ici_prod_Ici, Beam.ge_flag, Beam.ge_flag]

private theorem integral_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : ι → Measure α} (e : μ = ∑ i, s.mass i • ν i)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ i, wt i * ∫ x, f x ∂ν i := by
  rw [e, integrable_finsetSum_measure] at hf
  rw [e, integral_finsetSum_measure hf]
  simp_rw [integral_smul_nnreal_measure]
  rfl

theorem integral_law_eq {f : ℝ → ℝ} (hf : Integrable f F.law) :
    ∫ x, f x ∂F.law = ∑ i, wt i * ∫ x, f x ∂((p i).flag F).law :=
  s.integral_sum (s.law_eq F) hf

theorem integral_pairLaw_eq {f : ℝ × ℝ → ℝ} (hf : Integrable f (F.pairLaw G)) :
    ∫ x, f x ∂(F.pairLaw G) =
      ∑ i, wt i * ∫ x, f x ∂(((p i).flag F).pairLaw ((p i).flag G)) :=
  s.integral_sum (s.pairLaw_eq F G) hf

theorem mean_eq : F.mean = ∑ i, wt i * ((p i).flag F).mean :=
  s.integral_law_eq F F.l2.l1

theorem pair_eq : F.pair G = ∑ i, wt i * ((p i).flag F).pair ((p i).flag G) :=
  s.integral_pairLaw_eq F G (by
    rw [← Score.law_pairGrid]
    exact (F.toScore.realizes_fst G).integrable_mul (F.toScore.realizes_snd G) F.l2 G.l2)

theorem d1_eq : F.d1 G = ∑ i, wt i * ((p i).flag F).d1 ((p i).flag G) :=
  s.integral_pairLaw_eq F G (by
    rw [← Score.law_pairGrid]
    exact (((F.toScore.realizes_fst G).integrable F.l2.l1).sub
      ((F.toScore.realizes_snd G).integrable G.l2.l1)).abs)

theorem dist_sq_eq : dist F G ^ 2 = ∑ i, wt i * dist ((p i).flag F) ((p i).flag G) ^ 2 := by
  simp_rw [Score2.dist_eq, Score.d2_sq_eq_integral]
  apply s.integral_pairLaw_eq
  rw [← Score.law_pairGrid]
  exact (((F.toScore.realizes_fst G).memLp F.l2).sub
    ((F.toScore.realizes_snd G).memLp G.l2)).integrable_sq

theorem inRange_iff (a b : ℝ) :
    F.InRange a b ↔ ∀ i, ((p i).flag F).InRange a b := by
  change (Score2.constant a ≤ F ∧ F ≤ Score2.constant b) ↔ _
  rw [s.flag_le_iff, s.flag_le_iff, ← forall_and]
  simp only [Beam.flag_constant]
  rfl

end

section

variable (F G : ∀ i, (Y i).Flag A)

theorem pairLaw_paste :
    (s.paste F).pairLaw (s.paste G) = ∑ i, s.mass i • (F i).pairLaw (G i) := by
  rw [s.pairLaw_eq]
  simp only [flag_paste]

theorem mean_paste : (s.paste F).mean = ∑ i, wt i * (F i).mean := by
  rw [s.mean_eq]
  simp only [flag_paste]

theorem pair_paste :
    (s.paste F).pair (s.paste G) = ∑ i, wt i * (F i).pair (G i) := by
  rw [s.pair_eq]
  simp only [flag_paste]

theorem d1_paste :
    (s.paste F).d1 (s.paste G) = ∑ i, wt i * (F i).d1 (G i) := by
  rw [s.d1_eq]
  simp only [flag_paste]

theorem dist_sq_paste :
    dist (s.paste F) (s.paste G) ^ 2 = ∑ i, wt i * dist (F i) (G i) ^ 2 := by
  rw [s.dist_sq_eq]
  simp only [flag_paste]

@[simp] theorem paste_le_paste :
    s.paste F ≤ s.paste G ↔ ∀ i, F i ≤ G i := by
  rw [s.flag_le_iff]
  simp only [flag_paste]

theorem paste_inRange {a b : ℝ} (h : ∀ i, (F i).InRange a b) :
    (s.paste F).InRange a b :=
  (s.inRange_iff ..).mpr (by simpa only [flag_paste] using h)

@[simp] theorem paste_zero : s.paste (A := A) (fun _ => 0) = 0 :=
  s.flag_inj (by simp)

@[simp] theorem paste_constant (a : ℝ) :
    s.paste (A := A) (fun _ => Score2.constant a) = Score2.constant a :=
  s.flag_inj (by simp)

theorem adjoin_paste (D : S.Flag B) :
    X.adjoin (s.paste F) D = s.paste (fun i => (Y i).adjoin (F i) D) :=
  s.flag_inj (by simp)

theorem play_eq (D : S.Flag A) :
    X.play D = s.paste (fun i => (Y i).play D) :=
  s.flag_inj (by simp)

theorem paste_scale (a : ℝ) :
    s.paste (fun i => (F i).scale a) = (s.paste F).scale a :=
  s.flag_inj (by simp)

theorem paste_addConst (a : ℝ) :
    s.paste (fun i => (F i).addConst a) = (s.paste F).addConst a :=
  s.flag_inj (by simp)

theorem paste_add :
    s.paste (fun i => F i + G i) = s.paste F + s.paste G := by
  apply s.flag_inj
  intro i
  rw [(s.exact i).flag_add, flag_paste, flag_paste, flag_paste]

theorem paste_sup :
    s.paste (fun i => F i ⊔ G i) = s.paste F ⊔ s.paste G := by
  apply s.flag_inj
  intro i
  rw [(s.exact i).flag_sup, flag_paste, flag_paste, flag_paste]

theorem paste_inf :
    s.paste (fun i => F i ⊓ G i) = s.paste F ⊓ s.paste G := by
  apply s.flag_inj
  intro i
  rw [(s.exact i).flag_inf, flag_paste, flag_paste, flag_paste]

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Split
