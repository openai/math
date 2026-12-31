module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Valve
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Playback
import OAI.Analysis.Langlands.Growth.Tactic

/-! Organ attached to a player. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter Real
variable {E : Type} [Field E] [NumberField E]

namespace Modem
variable (m : Modem E) (s : Scale)

abbrev foyer : Alphabet := Lab.ofFinite (m.Hidden s)
def size := log (m.vol s)
def ratio := log (m.band s) / m.size s

lemma size_pos : 0 < m.size s := log_pos (m.vol_gt s)

lemma size_eq : m.size s = (s.M^100 + 1) * log (Nat.card m.R) := by
  rw [size, log_vol]
  simp [levels, Scale.M]

lemma mass_solo {S} (T : Thermal S) (r : T.rate = 1/m.size s) :
    T.mass (m.pack s).Solo = 1 := by
  change T.rate * m.size s = 1
  rw [r, div_mul_cancel₀ _ (m.size_pos s).ne']

lemma mass_foyer {S} (T : Thermal S) (r : T.rate = 1/m.size s) :
    T.mass (m.foyer s) = m.d * m.ratio s := by
  have c : Nat.card (m.foyer s) = (m.band s).val ^ m.d := by
    change Nat.card (Fin m.d → ZMod (m.band s)) = _
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [Thermal.mass, c, Nat.cast_pow, log_pow, ratio, r]
  ring

lemma ratio_lo : 1 ≤ m.ratio s := by
  unfold ratio
  apply (one_le_div (m.size_pos s)).mpr
  apply log_le_log (m.vol_pos s)
  apply le_trans _ (m.band_lo s)
  apply le_mul_of_one_le_right (m.vol_pos s).le
  exact one_le_exp_iff.mpr (by positivity)

lemma band_est :
    log (m.band s) ≤ m.size s + s.M^90 + log 2 := by
  rw [size, ← log_exp (s.M^90), ← log_mul (m.vol_pos s).ne' (exp_pos _).ne']
  rw [← log_mul (mul_pos (m.vol_pos s) (exp_pos _)).ne' (by norm_num)]
  apply log_le_log (by positivity)
  have h : 1 ≤ m.vol s * exp (s.M ^ 90) :=
    one_le_mul_of_one_le_of_one_le (m.vol_gt s).le (one_le_exp_iff.mpr (by positivity))
  linarith only [h, m.band_hi s]

variable {I : Type} {U : UFrame I}

lemma size_big (f : Frame U) : ∀ᶠ i in U.f, (f i).M^99 ≤ m.size (f i) := by
  have h : ∀ᶠ i in U.f, m.size (f i) = ((f i).M^100 + 1) * log (Nat.card m.R) :=
    .of_forall fun _ => m.size_eq _
  growth [f.huge, h, log_pos m.digit_size]

lemma ratio_hi (f : Frame U) :
    ∀ᶠ i in U.f, m.ratio (f i) ≤ 1 + 1/(f i).M^8 := by
  have h : ∀ᶠ i in U.f, (f i).M^90 + log 2 ≤ 1/(f i).M^8 * m.size (f i) := by
    growth [m.size_big f, f.huge]
  filter_upwards [h] with i hi
  apply (div_le_iff₀ (m.size_pos (f i))).mpr
  rw [add_mul,one_mul]
  linarith only [hi, m.band_est (f i)]

lemma foyer_small (f : Frame U) :
    ∀ᶠ i in U.f, (m.d:ℝ) * m.ratio (f i) ≤ (f i).M := by
  growth [m.ratio_hi f, f.huge]

end Modem

namespace Player
variable {m : Modem E} {s : Scale} {g : Geo} (f : Player m g s)

abbrev organ (T : Thermal g.S) : Organ g :=
  rackOrgan (Y := m.foyer s) T s (m.pack s) f.row f.col

open scoped BigOperators
private lemma ff (P : m.Hidden s → Prop) :
    fault (m.foyer s) P = 𝔼 x, failure (P x) := by
  exact fault_chart (A := m.foyer s) (X := m.Hidden s) P (Equiv.refl (m.Hidden s))

lemma sound (T : Thermal g.S) (r : T.rate = 1/m.size s)
    (hm : 1024 ≤ s.M) (hy : (m.d:ℝ)*m.ratio s ≤ s.M)
    (su : Supple T s) {S} (hp : f.Press S) :
    (f.organ T).Sound s S := by
  refine rackOrgan_sound T _ _ _ _ hm ?_ ((m.mass_foyer s T r).le.trans hy)
    (m.mass_solo s T r).le su ?_
  · change (levels s : ℝ) = _
    simp [levels, Scale.M]
  · intro L H hl hh w hw
    obtain ⟨z,h⟩ := hp hl hh w hw
    refine ⟨z,fun t => ?_⟩
    rw [ff]
    exact h t

end Player
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
