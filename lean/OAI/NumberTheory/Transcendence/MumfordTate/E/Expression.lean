module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRec
import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Effective Theorem E from period input to expressions
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix Effective

lemma FinalFlag.sysExtract
    {K : IntermediateField ℚ ℂ} {n u m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq u] [Fintype u] [DecidableEq m] [Fintype m]
    {X : Sys K n} {ρ : GK K →* GL m ZHat}
    {j : Matrix n u ℚ} {q : Matrix m u ℚ} (h : FinalFlag X ρ j q)
    {r : Matrix u n ℚ} {s : Matrix u m ℚ} (hr : r * j = 1) (hs : q * s = 1) :
    SysExtract X ρ (q * r) (j * s) := by
  intro p γ
  obtain ⟨D, h₁, h₂⟩ := h.compat p γ
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X.rho p γ).val, h₁]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (q.map _),
    ← Matrix.map_mul, hr, Matrix.map_one, Matrix.mul_one, ← h₂, Matrix.mul_assoc,
    ← Matrix.map_mul, hs, Matrix.map_one, Matrix.mul_one]
  all_goals simp

theorem EFromPeriod.algorithm
    {geo : GeoPred} {seed : SysData} (h : EFromPeriod geo)
    (a : GeoAlgorithm geo seed) (b : GeoByPeriod geo seed) :
    Algorithm seed := by
  eff_intro K _ i e _ inp (u, hu) (m, hm) j q X hX ρ flag
  eff_change finData u at hu
  eff_change finData m at hm
  eff_have : finData i
  · eff_apply GeoExpr.can_index_tag K seed i e eff_fst; eff
  eff_obtain r hr : FIND r : Matrix u i ℚ, r * j = 1
  · eff_search
    · exact minj_iff_leftInverse.mp flag.inj
    all_goals eff
  eff_obtain s hs : FIND s : Matrix u m ℚ, q * s = 1
  · eff_search
    · exact mulVec_surjective_iff_exists_right_inverse.mp flag.surj
    all_goals eff
  eff_obtain Y hY (fr) := (a.completion) K i e eff_snd ⟨X, hX⟩
  · eff
  · eff
  have hy : SysExtract Y ρ (q * r) (j * s) := by
    intro p γ
    have he : (X.rho p γ).val = (Y.rho p γ).val := by
      simpa [RSys.rho] using (a.unique e hX hY).comm (.et p γ)
    rw [← he]
    exact flag.sysExtract hr hs p γ
  eff_have pd : sysPeriodData geo K Y
  · eff_apply (b.of_made) K i Y
    · eff
    · eff
    · eff_use e
      eff_split
      · eff
      eff_split
      · eff
      · exact hY
  eff_apply h K i Y m _ _ ρ hy
  all_goals eff

end OAI.NumberTheory.Transcendence.MumfordTate.E
