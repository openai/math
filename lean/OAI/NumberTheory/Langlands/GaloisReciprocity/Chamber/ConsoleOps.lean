module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Console

public import OAI.Analysis.Langlands.Approx
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Supplying consoles, resolution estimates
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open scoped _root_.OAI.Analysis.Langlands
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

lemma Kick.Sound.mono {θ : Dial E} {d n G} {k : Kick θ d n G}
    {C C' H H' B B' δ δ' ε : ℝ}
    (h : k.Sound C H B δ ε)
    (hc : C ≤ C') (hh : H ≤ H') (hb : B ≤ B') (hd : δ ≤ δ') :
    k.Sound C' H' B' δ' ε where
  origin := h.origin
  lift := h.lift
  small z := (h.small z).mono hh hb
  round α x := (h.round α x).mono hc hc
  dither α := (h.dither α).trans hd

namespace Modem
variable (m : Modem E) (s : Frame U)

/-- Numeric eventual bounds used in choosing the lattice lift. -/
private lemma height (C : ℝ) (d : ℕ) :
    ∀ᶠ i in U.f, C * (m.vol (s i) / exp (-2*(s i).M ^ 86) ^ d) ≤
      m.vol (s i) * exp ((s i).M ^ 87) := by
  have hp : ∀ᶠ i in U.f, 0 < m.vol (s i) := Eventually.of_forall fun _ => m.vol_pos _
  growth unfold [Frame.M] [hp,s.m_huge]

theorem consoles : ∃ k : m.Fleet s, m.Works k := by
  let F (t : Scale) : ℕ+ :=
    ⟨⌈exp (2*t.M^84)⌉₊,Nat.ceil_pos.mpr (exp_pos _)⟩
  obtain ⟨C,_,k⟩ := Kick.provide m.θ
  have hf (i) : (F (s i) : ℝ) = (⌈exp (2*(s i).M^84)⌉₊ : ℝ) := rfl
  have he : ∀ᶠ i in U.f, (F (s i) : ℝ) * (2 * exp (-((s i).M ^ 85))) ≤ 1 := by
    simp_rw [hf]
    growth [s.huge]
  have hd : ∀ᶠ i in U.f, C / F (s i) ≤ exp (-((s i).M ^ 84)) := by
    simp_rw [hf]
    growth [s.huge]
  have hb : ∀ᶠ i in U.f, C * exp (-2*(s i).M ^ 86) ≤ exp (-((s i).M ^ 86)) := by
    growth [s.huge]
  have hc : ∀ᶠ i in U.f, C ≤ (s i).M := by growth [s.huge]
  have h : ∀ᶠ i in U.f, ∃ k, m.Valid (s i) k := by
    filter_upwards [he,hc,height m s C m.θ.r.dim,hb,hd] with i he hc hh hb hd
    obtain ⟨ki,w,hi⟩ := k m.d (m.depth (s i)) (m.band (s i)) (exp ((s i).M^88))
      (exp (-2*(s i).M^86)) (exp_pos _) (F (s i)) _ (exp_pos _).le he
    exact ⟨ki,w,hi.mono hc hh hb hd⟩
  let : ∀ i, Nonempty (m.Console (s i)) := fun _ => m.console_nonempty _
  exact U.eventually_exists.mp h

lemma vol_one : ∀ᶠ i in U.f, 1 < m.vol (s i) :=
  Eventually.of_forall fun _ => m.vol_gt _

lemma log_vol_lo :
    ∀ᶠ i in U.f, (s i).M ^ 99 ≤ log (m.vol (s i)) := by
  simp_rw [log_vol]
  growth unfold [levels, Scale.M] [s.huge,m.digit_size]

lemma log_vol_hi :
    ∀ᶠ i in U.f, log (m.vol (s i)) ≤ (s i).M ^ 101 := by
  simp_rw [log_vol]
  growth unfold [levels, Scale.M] [s.huge,m.digit_size]

lemma band_bottom :
    ∀ᶠ i in U.f, m.vol (s i) * exp ((s i).M^90) ≤ m.band (s i) :=
  Eventually.of_forall fun _ => m.band_lo _

lemma band_top :
    ∀ᶠ i in U.f, (m.band (s i) : ℝ) ≤ m.vol (s i) * exp ((s i).M^91) := by
  have h : ∀ᶠ i in U.f, (m.band (s i) : ℝ) ≤ m.vol (s i) * exp ((s i).M^90)+1 :=
    Eventually.of_forall fun _ => m.band_hi _
  growth [s.huge,m.vol_one s,h]

lemma band_above : ∀ᶠ i in U.f, m.vol (s i) ≤ m.band (s i) := by
  growth [s.huge,m.band_bottom s,m.vol_one s]

lemma band_one : ∀ᶠ i in U.f, 1 < (m.band (s i) : ℝ) := by
  growth [m.band_above s,m.vol_one s]

lemma band_cap : ∀ᶠ i in U.f, (m.band (s i) : ℝ) ≤ exp ((s i).M^102) := by
  growth [s.huge,m.band_top s,m.log_vol_hi s,m.vol_one s]

lemma log_difference :
    ∀ᶠ i in U.f, |log (m.band (s i)) - log (m.vol (s i))| ≤ (s i).M^91 := by
  growth [s.huge,m.band_top s,m.band_above s,m.vol_one s]

lemma log_ratio :
    (U.cls fun i => log (m.band (s i)) / log (m.vol (s i))) ≈ₙ 1 := by
  have h : ∀ᶠ i in U.f, log (m.band (s i)) / log (m.vol (s i)) - 1 =
      (log (m.band (s i)) - log (m.vol (s i))) / log (m.vol (s i)) := by
    exact Eventually.of_forall fun _ => div_sub_one (Real.log_pos (m.vol_gt _)).ne'
  growth [s.huge,m.log_difference s,m.log_vol_lo s,h]

lemma card_hidden (s : Scale) :
    log (Nat.card (m.Hidden s)) = m.d * log (m.band s) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow,Real.log_pow]

lemma hidden_rate :
    (U.cls fun i => (log (m.vol (s i)))⁻¹ * log (Nat.card (m.Hidden (s i)))) ≈ₙ
      U.std (m.d : ℝ) := by
  simp_rw [card_hidden]
  growth [m.log_ratio s]

private lemma budget :
    ∀ᶠ i in U.f, exp (-((s i).M ^ 109)) * (m.vol (s i) * exp ((s i).M^87))
      + m.d * exp ((s i).M^83) / exp ((s i).M^88) ≤ exp (-((s i).M^85)) := by
  growth [s.huge,m.vol_one s,m.log_vol_hi s]

private lemma deadline :
    ∀ᶠ i in U.f, exp (-((s i).M ^ 84)) +
      m.d * ((exp ((s i).M^88) * (m.vol (s i) * exp ((s i).M^87)) * exp ((s i).M^83)
        + 1) / m.band (s i)) ≤ exp (-((s i).M^82)) := by
  growth [s.huge,m.vol_one s,m.band_bottom s]

open _root_.NumberField
open scoped BigOperators

variable {m s} {k : m.Fleet s}

lemma Works.commute (h : m.Works k) :
    ∀ᶠ i in U.f, ∀ (α β : Fin m.d → ℝ) (c : 𝓞 E),
      (∀ j, |α j| ≤ exp ((s i).M^83)) →
      (∀ j, |β j| ≤ exp ((s i).M^83)) →
      |m.θ.r.σ c - α ⬝ᵥ β| ≤ exp (-((s i).M ^ 109)) →
      m.θ.r.Small c (exp ((s i).M^83)) →
      ∀ z : m.Mark (s i),
        (𝔼 y, failure ((k i).row α (y + (k i).col β z) =
          (k i).row α y + m.lift (s i) (m.θ.int c) * z))
          ≤ exp (-((s i).M^82)) := by
  have hb : ∀ᶠ i in U.f, exp ((s i).M^83) * exp (-((s i).M^86)) ≤
      exp (-((s i).M^85)) := by growth [s.huge]
  filter_upwards [h,hb,budget m s,deadline m s] with i hi hb hu hd α β c ha hk ht hs z
  have hp : 0 < (k i).W := by rw [hi.wave]; exact exp_pos _
  rw [← hi.wave] at hd hu
  refine (hi.cost.commute hp (exp_pos _).le ha hk hb ?_ hs z).trans hd
  exact (add_le_add_left (mul_le_mul_of_nonneg_right ht
    (mul_pos (m.vol_pos _) (exp_pos _)).le) _).trans hu

end Modem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
