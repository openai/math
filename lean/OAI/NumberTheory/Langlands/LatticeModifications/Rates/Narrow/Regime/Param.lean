module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NarrowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Parameters at the original and coarsening scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- Parameters in a regime supporting the elementary growth estimates.
Proofs about players use further, API-dependent thresholds. -/
structure Regime (ι : Type) [Fintype ι] where
  t : Tuner
  s : ℝ
  m : Micro
  f : Bool
  k : ℕ
  budget : Budget m s
  level : k ≤ s ^ (0.25 : ℝ)
  big : Big s
  brash : BrashM m
  compact : (t.width ι).C ≤ log s
  dim : Nat.card ι ≤ log s

namespace Regime

variable (q : Regime ι)

/-- Width law -/
abbrev W := q.t.width ι
/-- Narrow match precision -/
def Z := q.m.lg ^ 20
/-- Narrow and coarse bandwidth -/
abbrev R := Ink.width q.s q.k

/-- Original and narrow blur -/
def σ₀ := if q.f then q.m.finerBlur else q.m.ordinaryBlur
/-- Coarse blur -/
abbrev σ := Ink.blur q.s q.k

abbrev FinLab := q.m.msgLab
abbrev N := Ink.Sample.label q.t ι q.Z
abbrev C := letter q.t ι q.s

/-- Original, narrowed and coarse messages -/
abbrev src := fine q.t ι q.m q.f
abbrev slim : Msg ι Unit q.N := Ink.Sample.msg q.t ι q.Z q.R q.σ₀
abbrev coarse : Msg ι Unit q.C := Ink.msg q.t ι q.s q.k

lemma spos : 0 < q.s := q.big.pos
lemma tiny : exp q.s ≤ log q.m.lg := q.budget.tiny q.big

lemma Zbig : 1 ≤ q.Z := one_le_pow₀ q.m.lg_gt.le

lemma Rpos : 0 < q.R := Ink.width_pos ..
lemma Rlo : q.s - log 2 ≤ log q.R := Ink.log_width_low ..
lemma Rhi : log q.R ≤ 2*q.s := Ink.log_width_high q.big.1.le q.level

lemma σpos : 0 < q.σ := Ink.blur_pos ..
lemma σlo : -10*q.s ≤ log q.σ := Ink.log_blur_low q.big.1.le _
lemma σhi : log q.σ ≤ -3*q.s := Ink.log_blur_high q.big.1.le q.level

lemma σ₀pos : 0 < q.σ₀ := by unfold σ₀; split <;> positivity

positivity_by Regime.s _ using spos
positivity_by σ₀ _ using σ₀pos
positivity_by σ _ using σpos
positivity_by R _ using Rpos

lemma σ₀lo : -(q.m.lg ^ 7) ≤ log q.σ₀ := by
  unfold σ₀
  split
  · exact le_trans (by growth [q.brash]) (Speed.lt_log_dyad _).le
  · exact le_trans (by growth [q.brash]) (Speed.lt_log_dyad _).le

lemma σ₀hi : log q.σ₀ ≤ -(q.m.lg ^ 6) := by
  unfold σ₀
  split
  · exact (Speed.log_dyad_le _).trans (by growth [q.brash])
  · exact Speed.log_dyad_le _

lemma src_valid : q.src.Valid := ⟨fun _ => q.σ₀pos,fun _ h => by cases h⟩
lemma coarse_valid : q.coarse.Valid := Ink.valid ..

lemma slim_ripe [Nonempty ι] : RipeAt q.m (body q.s) q.slim := by
  refine ⟨Ink.Sample.valid _ _ _ _ _ q.σ₀pos, Nat.card_pos, ?_, fun _ => ⟨?_,?_⟩,
    fun h => (by cases h), ⟨?_,?_⟩, fun _ => ?_, ?_, ?_⟩
  · growth [q.brash,q.big,q.tiny,q.dim]
  · change _ ≤ -log q.σ₀
    growth [q.brash,q.σ₀hi]
  · change -log q.σ₀ ≤ _
    growth [q.brash,q.σ₀lo]
  · growth unfold [body,pot] [q.big]
  · growth unfold [body,pot] [q.brash,q.big,q.tiny]
  · change body q.s * q.σ₀ ≤ _
    growth unfold [body,pot] [q.brash,q.big,q.tiny,q.σ₀hi,q.σ₀pos]
  · refine Msg.Peels.mono (Ink.Sample.peels _ _ _ q.Rpos q.σ₀pos q.Zbig) ?_ ?_ ?_
    · growth unfold [body,pot] [q.big,q.Rlo,q.Rpos,q.compact,q.W.C_pos]
    · growth unfold [Z] [q.brash,q.big,q.tiny,q.σ₀lo,q.σ₀pos,q.Rhi,q.Rpos]
    · growth unfold [Z] [q.brash,q.big,q.tiny,q.compact]
  · refine (Ink.Sample.size _ _ _ q.Zbig).trans ?_
    growth unfold [Z] [q.brash,q.big,q.tiny,q.compact]

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
