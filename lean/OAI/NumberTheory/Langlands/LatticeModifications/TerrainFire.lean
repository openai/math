module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trigger
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog
import OAI.NumberTheory.Langlands.Fr.Height

/-!
Window-invariance of raw trigger hotness.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Digit Period Supply

variable {p : Nat.Primes}

namespace Traj

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Traj p ι} [Fr.DegreeAPI p]

private lemma scale (g : GL ι ℚ_[p.val]) :
    Fr.height (fun _ => Fr.rat g) = -ld g := by
  rw [Fr.height_const, Fr.deg_rat]
  change _ = -Real.log ‖g.val.det‖
  unfold logP
  rw [Padic.norm_eq_zpow_neg_valuation (show g.val.det ≠ 0 from g.det.ne_zero), Real.log_zpow]
  simp

lemma See.mean {g : GL ι ℝ} {D : ℝ} (h : T.See T' g D) (hd : 0 < D)
    (hs : StepOn T.M (slit p)) (hs' : StepOn T'.M (slit p)) :
    T'.mean = T.mean + ld g := by
  obtain ⟨d, h, rfl⟩ := h
  have hc : StepOn (fun _ => Fr.rat (castQ ℚ_[p.val] d)) (slit p) := StepOn.const _
  have hz := hs.map (fun x => Fr.rat (castQ ℚ_[p.val] d) * x)
  have he := (h.sub.height_le hd hz hs').antisymm (h.sup.height_le hd hs' hz)
  unfold Traj.mean
  rw [he, Fr.height_mul hc hs, scale, h.away.offVol]
  ring

lemma Fully.hot {k} (h : T.Fully T' 1) (hs : StepOn T'.M (slit p)) (ht : T.Hot k) :
    T'.Hot k := by
  refine ⟨⟨hs, ?_⟩, (h 1).bounded_one one_pos hs ht.2⟩
  rw [(h 1).mean one_pos ht.1.step hs, ld_one, add_zero, ht.1.mean]

end Traj

lemma Trigger.step {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y} {t : Terrain l y} {f : Face}
    (r : Trigger S f) (c : t.Center f) (b) :
    StepOn (r.path c b).M (slit p) :=
  (r.site c).plate.step_path _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications
