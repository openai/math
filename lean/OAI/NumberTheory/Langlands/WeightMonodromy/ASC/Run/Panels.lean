module

import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate.Display
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# Scores on columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {S : Static} {A : Alphabet}

section

variable {ι : Type*} [Fintype ι] {X : Screen S} {Y : ι → Screen S}
  {p : ∀ i, Beam X (Y i)} {w : ι → ℝ} (s : Split X Y p w)
  {F G : X.Flag A}
include s

theorem split_dist {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, dist ((p i).flag F) ((p i).flag G) ≤ a) :
    dist F G ≤ a := by
  apply le_of_sq_le_sq _ ha
  apply le_trans (b := X.rank * a^2) _ (mul_le_of_le_one_left (sq_nonneg _) X.rank_le_one)
  rw [s.dist_sq_eq, s.rank_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.nonneg i)
  rcases (Y i).rank_spec with e | e
  · rw [(Y i).trivial_flag ((p i).flag F) e, (Y i).trivial_flag ((p i).flag G) e, e]
    simp
  · rw [e, one_mul]
    exact pow_le_pow_left₀ dist_nonneg (h i) 2

theorem split_pair {a : ℝ} (h : ∀ i,
    ((p i).flag F).pair ((p i).flag G) = (Y i).rank * a) :
    F.pair G = X.rank * a := by
  rw [s.pair_eq, s.rank_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [h, mul_assoc]

theorem split_rk {D : X.Cut A} {a : ℝ} (h : ∀ i, rk ((p i).cut D) = (Y i).rank * a) :
    rk D = X.rank * a := by
  rw [s.rk_eq, s.rank_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [h, mul_assoc]

end

section

variable (X : Screen S)

theorem play_dist (f g : S.Flag A) :
    dist (X.play f) (X.play g) ≤ dist f g := by
  rw [Screen.dist_play]
  exact mul_le_of_le_one_left dist_nonneg X.rank_le_one

theorem play_size (f : S.Flag A) :
    dist (X.play f) 0 ≤ dist f 0 := by
  simpa only [Screen.play_zero] using play_dist X f 0

theorem play_trim (r : ℝ) (f : S.Flag A) :
    X.play (trim r f) = trim r (X.play f) := by
  simp [trim]

theorem run_trim {B} (R : Rack) (p : Port A B) (r : ℝ) (f : R.Flag A) :
    R.run p (trim r f) = trim r (R.run p f) := by
  simp [trim]

theorem flag_trim {X Y : Screen S} (b : Beam X Y) (r : ℝ) (f : X.Flag A) :
    b.flag (trim r f) = trim r (b.flag f) := by
  unfold trim
  rw [sup_comm, b.flag_sup_constant, b.flag_inf_constant, sup_comm]

/-- Fractional threshold depth with slope κ. -/
def depth (κ t : ℝ) (f : S.Flag A) : S.Flag A :=
  .constant 0 ⊔ ((f.addConst (-t)).scale κ⁻¹ ⊓ .constant 1)

theorem depth_range (κ t : ℝ) (f : S.Flag A) :
    (depth κ t f).InRange 0 1 := by
  simp only [depth, Score2.toScore_sup, Score2.toScore_inf, Score2.toScore_constant]
  exact ⟨le_sup_left, sup_le (Score.constant_mono zero_le_one) inf_le_right⟩

end

variable {K : Sky} [Fintype K.G] {F : Surface K S}
  (s : F.SlotLaw) (b : Plate) (σ : Side)
  (f : K.G → S.Flag A) {κ : ℝ}
include s

theorem panels :
    Split (F.slot (b.X K σ)) (fun g => F.slot (b.col σ g))
      (fun g => F.res (b.col_mask σ g)) ((b.X K σ).weights (b.col σ)) :=
  s.split (b.partition K σ)

theorem panel_wind (κ) (g : K.G) :
    (F.res (b.col_mask σ g)).flag (b.wind F σ κ f) =
      (F.age (b.col σ g)).scale κ + (F.slot _).play (f g) := by
  rw [Plate.wind, (s.res_exact _).flag_add, Beam.flag_scale, s.res_age, b.flag_display _ _ s]

theorem panel_ge_wind (hκ : 0 < κ) (t) (g : K.G) :
    (F.res (b.col_mask σ g)).cut ((b.wind F σ κ f).ge t) =
      F.layer (b.col σ g) (depth κ t (f g)) := by
  rw [← Beam.ge_flag, panel_wind s, Surface.ge_age_slope _ _ hκ, depth, s.layer_clip]

theorem panel_layer (g : K.G) :
    (F.res (b.col_mask σ g)).cut (b.layer F σ f) = F.layer (b.col σ g) (f g) := by
  rw [Plate.layer, ← Beam.ge_flag, panel_wind s]
  have e (X) : ((F.age X).scale 1 : (F.slot X).Flag A) = F.age X := by
    apply Score2.toScore_injective
    simp
  rw [e]
  rfl

theorem wind_ge (hκ : 0 < κ) (t) :
    (b.wind F σ κ f).ge t = b.layer F σ (fun g => depth κ t (f g)) := by
  apply (panels s b σ).inj
  intro g
  rw [panel_ge_wind s b σ f hκ, panel_layer s]

theorem display_size {a : ℝ} (ha : 0 ≤ a) (h : ∀ g, dist (f g) 0 ≤ a) :
    dist (b.display F σ f) 0 ≤ a := by
  apply split_dist (panels s b σ) ha
  intro g
  rw [Beam.flag_zero, b.flag_display _ _ s]
  exact (play_size _ _).trans (h g)

theorem display_tail {a r : ℝ} (ha : 0 ≤ a)
    (h : ∀ g, dist (f g) (trim r (f g)) ≤ a) :
    dist (b.display F σ f) (trim r (b.display F σ f)) ≤ a := by
  apply split_dist (panels s b σ) ha
  intro g
  rw [flag_trim, b.flag_display _ _ s, ← play_trim]
  exact (play_dist _ _ _).trans (h g)

theorem display_mean (h : ∀ g, (f g).mean = 0) :
    (b.display F σ f).mean = 0 := by
  rw [(panels s b σ).mean_eq]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [b.flag_display _ _ s, Screen.mean_play, h, mul_zero, mul_zero]

theorem display_range {a c : ℝ} (h : ∀ g, (f g).InRange a c) :
    (b.display F σ f).InRange a c := by
  rw [(panels s b σ).inRange_iff]
  intro g
  rw [b.flag_display _ _ s]
  exact Screen.play_inRange _ (h g)

variable {b σ} {c : Plate} {τ : Side}

theorem res_display (h : (c.X K τ).Mask (b.X K σ)) :
    (F.res h).flag (b.display F σ f) = c.display F τ f := by
  apply (panels s c τ).flag_inj
  intro g
  have m : (c.col τ g).Mask (b.col σ g) := by
    refine h.mono fun z hz => ?_
    by_cases hg : z.2 = g
    · simpa [Plate.X, Plate.col, Profile.slab, Profile.coe_bar, Set.indicator, hg] using hz
    · simp [Plate.col, Profile.coe_bar, Set.indicator, hg]
  rw [c.flag_display _ _ s, ← Beam.flag_comp, ← s.res_trans, s.res_trans m (b.col_mask σ g),
    Beam.flag_comp, b.flag_display _ _ s, Beam.flag_play]

theorem res_wind (h : (c.X K τ).Mask (b.X K σ)) (κ : ℝ) :
    (F.res h).flag (b.wind F σ κ f) = c.wind F τ κ f := by
  unfold Plate.wind
  rw [(s.res_exact h).flag_add, Beam.flag_scale, s.res_age, res_display s]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
