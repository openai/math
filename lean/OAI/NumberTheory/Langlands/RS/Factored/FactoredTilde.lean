module

public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.RS.Factored
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.MaxK

/-! Factorization for dual functions. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
  {W : MGL n (Adele F) → ℂ} {w : ∀ v : Place F, MGL n v.Comp → ℂ} {c : ℂ}

theorem Factored.tilde (hw : Factored W w c) :
    Factored (tilde W) (fun v => tilde (w v)) c where
  continuous v := (hw.continuous v).comp
    (continuous_const.mul continuous_contragredient)
  normalized := by
    rw [Place.eventually_iff_finite]
    filter_upwards [Place.eventually_iff_finite.mp hw.normalized] with v h g hg
    apply h
    refine (maxK ..).mul_mem long_mem_maxK (mem_maxK_iff.mpr ?_)
    obtain ⟨h₁, h₂⟩ := mem_maxK_iff.mp hg
    exact ⟨fun i j => h₂ j i, fun i j => h₁ j i⟩
  eq g := by
    rw [RS.tilde, hw.eq]
    simp only [eval, map_mul, map_long, map_contragredient, RS.tilde]

end OAI.NumberTheory.Langlands.RS
