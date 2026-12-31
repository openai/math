module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeDepth
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.BareGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Slot layers

API for the early and layer constructions; imports the auxiliary files
for bare + static flags in general.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet}

theorem layer_eq_depth (X : Shape K) (d : S.Flag A) :
    F.layer X d = (F.slot X).depth (F.age X) d := rfl

/-- Changing the slope. -/
theorem ge_age_slope (X : Shape K) (d : S.Flag A) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ((F.age X).scale κ + (F.slot X).play d).ge t =
      F.layer X ((d.addConst (-t)).scale κ⁻¹) :=
  Screen.ge_slope _ _ hκ _

namespace SlotLaw

variable (h : F.SlotLaw)
include h

section
variable (X : Shape K)

theorem layer_eq_iSup (d : S.Flag A) :
    F.layer X d = ⨆ s ∈ Set.Icc (0:ℝ) 1, F.early X s ⊓ (F.slot X).st (d.ge s) := by
  rw [layer_eq_depth, (h.isAge X).depth_eq_iSup]
  simp_rw [h.ge_age, neg_neg]

theorem layer_constant (t : ℝ) :
    F.layer X (.constant t) = F.early X t (A := A) := by
  rw [layer_eq_depth, Screen.depth_constant, h.ge_age, neg_neg]

theorem layer_ind (x : S.Cut A) :
    F.layer X (.ind x) = (F.slot X).st x :=
  (h.isAge X).depth_ind x

theorem layer_clip (d : S.Flag A) :
    F.layer X (.constant 0 ⊔ (d ⊓ .constant 1)) = F.layer X d :=
  (h.isAge X).depth_clip d

theorem layer_inf (d e : S.Flag A) :
    F.layer X (d ⊓ e) = F.layer X d ⊓ F.layer X e :=
  (h.isAge X).bare.depth_inf ..

theorem layer_sup (d e : S.Flag A) :
    F.layer X (d ⊔ e) = F.layer X d ⊔ F.layer X e :=
  (h.isAge X).bare.depth_sup ..

theorem layer_mono : Monotone (F.layer X (A := A)) :=
  (h.isAge X).bare.depth_mono

theorem push_layer (p : Port A B) (d : S.Flag A) :
    (F.slot X).push p (F.layer X d) = F.layer X (S.run p d) := by
  rw [layer_eq_depth, Screen.push_depth, h.run_age, layer_eq_depth]

theorem rk_layer (d : S.Flag A) (hd : d.InRange 0 1) :
    rk (F.layer X d) = (F.slot X).rank * d.mean :=
  (h.isAge X).rk_depth _ hd

theorem rdist_layer (d e : S.Flag A) (hd : d.InRange 0 1) (he : e.InRange 0 1) :
    rdist (F.layer X d) (F.layer X e) = (F.slot X).rank * d.d1 e :=
  (h.isAge X).rdist_depth _ _ hd he

theorem rk_layer_inf_st (d : S.Flag A) (hd : d.InRange 0 1) (x : S.Cut A) :
    rk (F.layer X d ⊓ (F.slot X).st x) = (F.slot X).rank * d.pair (.ind x) :=
  (h.isAge X).rk_depth_inf_st _ hd x

end

variable {X Y : Shape K}

theorem res_layer (m : Y.Mask X) (d : S.Flag A) :
    (F.res m).cut (F.layer X d) = F.layer Y d := by
  rw [layer_eq_depth, (h.isAge X).bare.cut_depth, h.res_age m, layer_eq_depth]

theorem into_layer {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (p : Y.Starts X) (frac : ∀ᵐ z ∂K.κ, Y.thick z = s * X.thick z)
    (d : S.Flag A) (hd : d.InRange 0 1) :
    F.into p (F.layer Y d) = F.layer X (d.scale s) := by
  rcases hs.1.eq_or_lt with e|pos
  · subst s
    have zero : d.scale 0 = .constant 0 :=
      Score2.toScore_injective d.scale_zero
    rw [zero, h.layer_constant]
    apply le_antisymm
    · conv_rhs => rw [← mul_one (0:ℝ)]
      rw [← h.into_early hs p frac ⟨zero_le_one, le_rfl⟩, h.early_top Y le_rfl]
      exact h.into_mono p le_top
    · rw [h.early_bot X le_rfl]
      exact bot_le

  rw [h.layer_eq_iSup Y, h.layer_eq_iSup X]
  simp_rw [h.into_iSup]
  have bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : s*t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
  have ge (t : ℝ) : (d.scale s).ge t = d.ge (t/s) := d.ge_scale pos _
  have eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
      F.into p (F.early Y t ⊓ (F.slot Y).st (d.ge t)) =
        F.early X (s*t) ⊓ (F.slot X).st ((d.scale s).ge (s*t)) := by
    rw [← Beam.cut_st (F.crop p), h.into_inf_crop, h.into_early hs p frac ht,
      ge, mul_div_cancel_left₀ _ pos.ne']
  apply le_antisymm
  · refine iSup₂_le fun t ht => ?_
    rw [eq ht]
    exact le_iSup₂_of_le _ (bound ht) le_rfl
  · refine iSup₂_le fun t ht => ?_
    by_cases le : t/s ≤ 1
    · have ht' : t/s ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hs.1, le⟩
      refine le_iSup₂_of_le _ ht' ?_
      rw [eq ht', mul_div_cancel₀ _ pos.ne']
    · have bot : d.ge (t/s) = ⊥ := by
        apply bot_unique
        simpa [le] using hd.2 (t/s)
      rw [ge, bot, Screen.st_bot, inf_bot_eq]
      exact bot_le

/-- Arbitrary transmission of a layer cut. -/
theorem cut_layer {R : Screen S} (b : Beam (F.slot X) R) (d : S.Flag A) :
    b.cut (F.layer X d) = R.depth (b.flag (F.age X)) d := by
  rw [layer_eq_depth, (h.isAge X).bare.cut_depth]

end SlotLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
