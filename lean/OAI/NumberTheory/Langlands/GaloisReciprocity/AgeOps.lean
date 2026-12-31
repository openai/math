module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.PrefixOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceDrum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Age clock and early prefixes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky}

namespace Shape

theorem mass_head (X : Shape K) (t : ℝ) :
    (X.head t).mass = max (min t 1) 0 * X.mass :=
  X.side.mass_smul (min t 1).toNNReal X.thick

theorem head_mono (X : Shape K) {s t : ℝ} (h : s ≤ t) :
    (X.head s).Starts (X.head t) :=
  .of_forall fun z => by
    rw [thick_head, thick_head]
    exact mul_le_mul_of_nonneg_right (max_le_max (min_le_min h le_rfl) le_rfl)
      (X.thick.nonneg_apply z)

theorem Starts.head {X Y : Shape K} (p : Y.Starts X) (t : ℝ) :
    (Y.head t).Starts (X.head t) :=
  p.mono fun z hz => by
    rw [thick_head, thick_head]
    exact mul_le_mul_of_nonneg_left hz (le_max_right ..)

end Shape

namespace Surface.SlotLaw

variable {S : Static} {F : Surface K S} (h : F.SlotLaw)

include h

section
variable (X : Shape K) {A : Alphabet}

theorem monotone_early : Monotone (fun t => F.early X t (A := A)) :=
  fun {_ t} le => h.into_top_mono (X.head_mono le) (X.head_starts t)

theorem rk_early (t : ℝ) : rk (F.early X t (A := A)) =
    (F.slot X).rank * max (min t 1) 0 := by
  rcases (F.slot X).rank_spec with h0|h1
  · rw [(F.slot X).trivial_cut h0 (F.early X t (A := A)), Rack.rk_top, h0, zero_mul]
  · rw [h1, one_mul]
    apply mul_left_cancel₀ ((h.slot_rank X).mp h1).ne'
    change F.len _ = _
    rw [early, h.len_into (X.head_starts t) rfl, h.len_top, Shape.mass_head, mul_comm]

theorem early_bot {t : ℝ} (ht : t ≤ 0) : F.early X t (A := A) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [h.rk_early, max_eq_right ((min_le_left ..).trans ht), mul_zero, rk_bot]

theorem early_top {t : ℝ} (ht : 1 ≤ t) : F.early X t (A := A) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [h.rk_early, min_eq_right ht, max_eq_left zero_le_one, mul_one, Rack.rk_top]

open Filter Topology in
theorem ge_age (t : ℝ) : (F.age X (A := A)).ge t = F.early X (-t) := by
  let g : ℝ → (F.slot X).Cut A := fun s => F.early X (-s)
  let T : Score ((F.slot X).Cut A) := {
    ge := g
    ge_eq := fun s => by
      refine eq_of_le_of_rk_ge (le_iInf₂ fun u hu => h.monotone_early X
        (neg_le_neg hu.le)) ?_
      have cont : Continuous (fun s => rk (g s)) := by
        simp_rw [g, h.rk_early]
        fun_prop
      apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Iio s))
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact rk_mono (iInf₂_le u hu)
    iSup_ge_eq_top := top_unique ((show g (-1) = ⊤ from h.early_top X (by simp)).ge.trans
      (le_iSup g _))
    iInf_ge_eq_bot := bot_unique ((iInf_le g 0).trans (h.early_bot X (by simp)).le)
  }
  have bd : T.Bounded := by
    refine ⟨-1, 0, fun s => ?_, fun s => ?_⟩ <;> rw [Score.ge_constant] <;> split
    · exact (h.early_top X (show 1 ≤ -s by linarith)).ge
    · exact bot_le
    · exact le_top
    · exact (h.early_bot X (neg_nonpos.mpr (not_le.mp (by assumption)).le)).le
  have ex : ∃ T : (F.slot X).Flag A, ∀ s, T.ge s = F.early X (-s) :=
    ⟨⟨T, bd.l2⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec ex t

theorem push_early {B} (p : Port A B) (t : ℝ) :
    (F.slot X).push p (F.early X t) = F.early X t := by
  rw [early, ← h.into_push, Rack.push_top, ← early]

theorem run_age {B} (p : Port A B) :
    (F.slot X).run p (F.age X) = F.age X :=
  Score2.ext (funext fun t => by rw [Rack.ge_run, h.ge_age, h.ge_age, h.push_early])

theorem isAge : (F.slot X).IsAge (A := A) (F.age X) where
  bare := ⟨_, h.run_age X _⟩
  rk_ge t := by rw [h.ge_age, h.rk_early]

theorem occ_early (t : ℝ) :
    ∀ᵐ z ∂K.κ, F.occ (F.early X t (A := A)) z =
      max (min t 1) 0 * X.thick z :=
  h.occ_into_top (X.head_starts t)

end

section
variable {X Y : Shape K} {A : Alphabet}

theorem res_early (m : Y.Mask X) (t : ℝ) :
    (F.res m).cut (F.early X t (A := A)) = F.early Y t := by
  rw [res, early, early,
      h.crop_into_base m.starts (X.head_starts t) (Y.head_starts t) (m.starts.head t),
      Beam.cut_top]
  filter_upwards [m, X.head_starts t] with z hz le
  by_cases hn : Y.thick z = 0
  · rw [Shape.thick_head, hn, mul_zero, min_eq_left ((X.head t).thick.nonneg_apply z)]
  · rw [hz hn, min_eq_right le, Shape.thick_head, hz hn, Shape.thick_head]

theorem res_age (m : Y.Mask X) :
    (F.res m).flag (F.age X (A := A)) = F.age Y :=
  Score2.ext (funext fun t => by rw [Beam.ge_flag, h.ge_age, h.ge_age, h.res_early])

/-- Embed early prefixes along a fractional inclusion. -/
theorem into_early {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (p : Y.Starts X) (frac : ∀ᵐ z ∂K.κ, Y.thick z = s * X.thick z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F.into p (F.early Y t (A := A)) = F.early X (s*t) := by
  rw [early, early, ← h.into_trans]
  apply h.into_top_congr
  filter_upwards [frac] with z hz
  have n := mul_nonneg hs.1 ht.1
  have b := (mul_le_of_le_one_right hs.1 ht.2).trans hs.2
  rw [Shape.thick_head, Shape.thick_head, hz, min_eq_left ht.2, max_eq_left ht.1,
      min_eq_left b, max_eq_left n]
  ring

end
end Surface.SlotLaw
end OAI.NumberTheory.Langlands.GaloisReciprocity
