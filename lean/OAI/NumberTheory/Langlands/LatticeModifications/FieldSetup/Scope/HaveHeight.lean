module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Safe
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Growth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Rebase
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Accounting
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Scale

/-! # Trajectory height laws -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Fr MGL Period Plate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

lemma period_thick [HaveRep] (B : ℝ) (n : ℕ) {K} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ {a s} {X : l.Plate a s}, X.Thick n →
      ∀ {H}, 1 ≤ H → toAuto X.h ∈ S.roof K H →
      ∀ {u}, ‖u‖ ≤ B → ∀ v b m,
        (X.period (S.dial u v) b m).Thick (C * H * (p.val : ℝ) ^ m.natAbs) := by
  obtain ⟨C,hC,h⟩ := l.seed_thick n B hK
  refine ⟨C,hC,?_⟩
  rintro a s X hx H _ ⟨g,he,hd,hg,hH⟩ u hu v b m
  let d := S.dial u v
  let Y : l.Plate a s := {X with h := g}
  have hY := h Y hx hd hg hu v b
  have hX : (X.period d b 0).Thick (C*H) := by
    rw [Period.Thick,rebase_period (Y := Y) he.symm rfl]
    exact hY.mono (mul_le_mul_of_nonneg_left hH hC.le)
  rw [period,rung,zpow_zero,one_mul] at hX
  exact hX.scale m


variable [HaveBridge]

lemma guarded (B : ℝ) :
    ∃ r : ℕ, ∀ {a s} {X : l.Plate a s}, X.Realized →
      ∀ {n}, X.Thick n →
      ∀ {u}, ‖u‖ ≤ B → ∀ v {m}, n + r ≤ m →
        X.Guarded (S.dial u v) m := by
  obtain ⟨r,h⟩ := S.range_bound p B
  refine ⟨Fintype.card S.Leg + 1 + r,?_⟩
  intro _ _ X hx n hn u hu v m hm b j
  obtain ⟨t,ht⟩ := exists_safe hx hn
  exact ⟨_, mul_pos (mul_pos (Real.exp_pos _) ht.pos) (Real.exp_pos _),
    ht.bounds (h hu v) b j hm⟩

public lemma haveHeight [HaveRep] (hr : S.RoofLaws) : l.HeightLaws where
  exists_thick := Plate.exists_thick
  clear := by
    intro _ _ _ hx _ _ hc ht k hz
    simpa using hx.renew hz Nat.zero_lt_one ht (k := k) (by simp) hc
  bounds B := by
    obtain ⟨r,h⟩ := S.range_bound p B
    refine ⟨_,Real.exp_pos (-(r:ℝ)), Fintype.card S.Leg + 1 + r, ?_⟩
    intro _ _ _ hx _ _ ht he hs hc _ hu v b j _ hm
    exact Safe.bounds ⟨hx,ht,he,hs,hc⟩ (h hu v) b j hm
  guarded := guarded l
  period_vol := Plate.period_vol
  period_thick := period_thick l
  compact_bound B n _ hD := by
    obtain ⟨K,hK,H,hH,h⟩ := hr.covers hD
    obtain ⟨C,hC,h₁⟩ := period_thick l B n hK
    obtain ⟨r,h₂⟩ := guarded l B
    have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
    let k := n+r
    refine ⟨C * H * (p : ℝ) ^ k, by positivity, ?_⟩
    intro _ _ X hx hn he u hu v b j
    obtain ⟨d,hd,hg⟩ := h₂ hx hn hu v le_rfl b j
    specialize h₁ hn hH (h he) hu v b
    have hh : (X.period (S.dial u v) b (-k)).Thick (C * H * (p : ℝ) ^ k) := by
      simpa using h₁ (-k)
    exact ⟨d,hd, _, _, hg, hh, h₁ k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

