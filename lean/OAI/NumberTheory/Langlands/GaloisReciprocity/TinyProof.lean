module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.Tiny
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Tiny energy, uniformly over a tower. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve Filter LieQuotient
open scoped ENNReal

theorem tiny_uniform [HaveTapeTransfer] [ModesTheory.{0}] [TinyTheory.{0}] [HaveLevelWave]
    {B : Base} [B.Valid] [Arith.Ambient B.R] (T : Tower B) [T.Valid] :
    ∀ᶠ m in atTop, ∀ c : Backdrop T, c.sky.Tiny m := by
  let b : Backdrop T := ⟨⊥, fun _ ↦ False, fun _ ↦ 1, T.motion ⊥⟩
  obtain ⟨C,H⟩ := TinyTheory.tiny (Tower.Valid.level b.q).spectrum 1
  obtain ⟨m₀,h₀⟩ := eventually_atTop.1 (H 100)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop m₀] with m hm hm₀ c t ht u
  obtain ⟨f,v,hv,heq,-,hmass,hmin,hs,hE⟩ := h₀ t (hm₀.trans ht)
  have h : b.q ≤ c.q := bot_le
  let z : TimeGroup c.q.G := (.ofAdd u, 1)
  let g := (f.pull (projOfLE h)).left z
  have eq (y : TimeGroup c.q.G) :
      (TimeGroup.map (projOfLE h) (z⁻¹ * y)).1.toAdd = y.1.toAdd - u := by
    simp [z, sub_eq_add_neg, add_comm]
  have eq' (y : TimeGroup c.q.G) :
      g y = f (TimeGroup.map (projOfLE h) (z⁻¹ * y)) := rfl
  have hE' : c.sky.energy g ≤ ENNReal.ofReal (Real.exp (u - 100*t)) := by
    rw [c.energy_left, c.energy_pull b h, show u - 100*t = u + -100*t by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl hE
  have hcont : Continuous g := by
    rw [show g.toFun = fun y ↦ v (y.1.toAdd - u) from
      funext fun y ↦ by rw [eq', heq, eq]]
    exact hv.continuous.comp (by fun_prop)
  refine ⟨g, ⟨Eventually.of_forall fun _ ↦ hcont.continuousAt,
      (hE'.trans_lt ENNReal.ofReal_lt_top).ne⟩, ?_, ?_, ?_, ?_,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE').trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)⟩
  · rintro y ⟨h1,h2⟩
    rw [eq']
    apply hmin
    rw [window, Set.mem_ofPred, eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Profile.mass_left, Profile.mass_pull _ _ (projOfLE_surjective _)]
    linarith [f.moment_nonneg]
  · rw [Profile.moment_left, Profile.moment_pull _ _ (projOfLE_surjective _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [f.mass_nonneg]) (Real.exp_pos _).le
  · intro y hy
    rw [eq'] at hy
    rw [← eq]
    exact hs hy

end OAI.NumberTheory.Langlands.GaloisReciprocity
