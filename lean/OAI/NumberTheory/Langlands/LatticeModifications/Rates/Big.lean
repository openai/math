module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Large markers for rate estimates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Analysis.Langlands

open Real Filter

abbrev Big (x : ℝ) : Prop :=
  1 < x ∧ 1000000000000 ≤ log x ∧ log x ≤ x ^ (0.000001 : ℝ)

lemma big : ∀ᶠ x in atTop, Big x := by
  apply Growth.atTopReal
  intro U _ h
  unfold Big
  apply Eventually.and
  · growth [h]
  apply Eventually.and <;> growth [h]

abbrev BrashM (m : Micro) :=
  Big m.M ∧ Big m.lg ∧ log m.M = m.lg

lemma brashM : ∀ᶠ m in comap Micro.M atTop, BrashM m :=
  (tendsto_comap.eventually big).and
    (((tendsto_log_atTop.comp tendsto_comap).eventually big).and (Eventually.of_forall fun _ => rfl))

/-- Working range of caps. -/
abbrev Brash (m : Micro) (B : ℝ) :=
  1000000000 ≤ B ∧ B ≤ exp √m.lg

section
variable {m : Micro} {s B : ℝ}

lemma Budget.low_log (h : Budget m s) : s^2 ≤ log (log m.lg) + 1 := by
  have ha : 2 ≤ m.trunc := by
    have : (1:ℝ) < m.trunc := (one_lt_pow₀ h.one_lt (by norm_num)).trans_le h.avail
    exact_mod_cast this
  have h0 : 0 ≤ log (log m.lg) := by
    by_contra! hh
    rw [Micro.trunc,Nat.floor_of_nonpos hh.le] at ha
    contradiction
  simpa [Micro.trunc] using h.avail.trans (by
    simpa [Micro.trunc] using Nat.floor_le h0)

lemma Budget.tiny (h : Budget m s) (hs : Big s) :
    exp s ≤ log m.lg := by
  growth [hs,h.low_log,log_pos m.lg_gt]

lemma Budget.large {P : Micro → Prop} (hp : ∀ᶠ m in comap Micro.M atTop, P m) :
    ∀ᶠ s in atTop, ∀ m : Micro, Budget m s → P m := by
  obtain ⟨_,ha,hap⟩ := hp
  obtain ⟨a,ha⟩ := mem_atTop_sets.mp ha
  filter_upwards [eventually_ge_atTop a,big] with s hs hs'
  intro m h
  refine hap (ha _ (hs.trans ?_))
  growth unfold [Micro.lg] [h.tiny hs',hs',m.lg_gt,m.gt]

lemma Budget.brash (h : Budget m s) (hs : Big s) : Brash m (cap s) := by
  constructor
  · growth unfold [cap,pot] [hs]
  · growth unfold [cap,pot] [hs,h.tiny hs,m.lg_gt]

lemma Brash.lo (h : Brash m B) : 1000000000 ≤ B := h.1
lemma Brash.pos (h : Brash m B) : 0 < B := (by norm_num : (0:ℝ) < 1000000000).trans_le h.1

lemma Brash.hi (h : Brash m B) (hm : BrashM m) :
    B ≤ m.M ^ (0.000001 : ℝ) := by
  have : √m.lg ≤ 0.000001 * m.lg := by growth [hm]
  growth [hm,h,this]

lemma BrashM.mega (hm : BrashM m) : 1000000000 ≤ m.lg := by growth [hm]
lemma Big.pos (hs : Big s) : 0 < s := zero_lt_one.trans hs.1

end
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
