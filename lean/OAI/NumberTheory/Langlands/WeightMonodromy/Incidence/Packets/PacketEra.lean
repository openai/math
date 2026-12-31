module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Harbor
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth.SmoothWide
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Closure: packets for smooth and height

Implement the Venue by arithmetic settings, provide meshes/scales for
the requested parameters, and normalize via the given panel.

Complete over sharp Chebotarev and the restriction theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

open Analysis.Langlands

open Restr Real _root_.Filter

variable {K K₀ : GField} {bad : Set (FinPlace ℚ)} {R : ℝ}

private lemma framed (le : K₀ ≤ K) (h : (K₀.d : ℝ) ≤ R) :
    Framed le R (RegularSet K R) where
  degree := h
  fiberReg i := ⟨K₀, le, h, fun g g' he => by simp [fiber, he]⟩
  full := ⟨K₀, le, h, by simp⟩

private def radius (D T : ℝ) : ℝ := max (T ^ 2) (T ^ D)

private lemma radius_large (D c : ℝ) : ∀ᶠ T in atTop, c ≤ radius D T := by
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop 1] with T h h'
  exact (h.trans (by nlinarith only [h'] : T ≤ T^2)).trans (le_max_left ..)

private lemma harbor [PNT.SharpChebotarev] (hr : RestrictionThm)
    (hb : bad.Finite) (D : ℝ) :
    ∀ᶠ T in atTop, ∀ K, Allowed bad D T K →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        Nonempty (Harbor K bad T (radius D T) Ω rate) := by
  filter_upwards [get_harbor hr hb] with T h K hk
  exact h _ (le_max_left ..) K hk.unram (hk.rd.trans (le_max_right ..))

private lemma wide (D : ℝ) {α : ℝ} (h : 0 < α) (h' : α < 1) :
    ∀ᶠ T in atTop, Wide T (T ^ α) (radius D T) := by
  apply Growth.atTopReal
  intro U _ ht
  have h1 : ∀ᶠ T in U.f, 2 ^ 100 ≤ T ^ α := by growth [ht, h]
  have h2 : ∀ᶠ T in U.f, 10 * T ^ α ≤ T := by growth [ht, h']
  have h3 : ∀ᶠ T in U.f, radius D T ≤ exp (T ^ α / 1000000) := by
    growth unfold [radius] [ht, h]
  have h4 : ∀ᶠ T in U.f, (log T)^2 ≤ T ^ α / 1000 := by growth [ht, h]
  filter_upwards [h1, h2, h3, h4] with _ a b c d
  exact ⟨a, b, le_max_left .., c, d⟩

private lemma eventual_gap (D : ℝ) {η μ : ℝ}
    (hp : 0 < η) (h : η < 1 / 16) (hm : 0 < μ) :
    ∀ᶠ T in atTop, Smooth.Gap η μ T (T ^ (0.7 : ℝ)) (radius D T) := by
  have g := wide D (by norm_num : (0 : ℝ) < 0.7) (by norm_num)
  have h1 : ∀ᶠ T in atTop, T ^ (0.7 : ℝ) ≤ η * T := by
    apply Growth.atTopReal; intro U _ ht; growth [ht, hp]
  have h2 : ∀ᶠ T in atTop, μ + 4 ≤ T ^ (0.7 : ℝ) / 10 := by
    apply Growth.atTopReal; intro U _ ht; growth [ht]
  filter_upwards [g, h1, h2] with T w hle hx
  exact ⟨w, le_rfl, hle, by nlinarith only [h, w.T_one], hm, hx⟩

public theorem Smooth.packet_core [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Smooth.PacketTheorem := by
  intro K₀ bad D η μ hb heta heta' hmu
  filter_upwards [eventual_gap D heta heta' hmu, radius_large D K₀.d, harbor hr hb D]
  intro T hg hd ha K le hk Ω _ _ rate hrate
  obtain ⟨h⟩ := ha K hk Ω rate hrate
  obtain ⟨_, hx, hp⟩ := Smooth.run hg (framed le hd) h.armed
  exact ⟨h.normal hx, hp⟩

public theorem Height.packet_core [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Height.PacketTheorem := by
  intro K₀ bad D α hb hα hα'
  refine ⟨Height.bound K₀, (by norm_num : (1 : ℝ) ≤ 16).trans Height.bound_large, ?_⟩
  filter_upwards [wide D hα hα', radius_large D K₀.d, harbor hr hb D]
  intro T hw hd ha K le hk Ω _ _ rate hrate
  obtain ⟨h⟩ := ha K hk Ω rate hrate
  obtain ⟨_, hx, hp⟩ := Height.run hw (framed le hd) h.armed
  exact ⟨h.normal hx, hp⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
