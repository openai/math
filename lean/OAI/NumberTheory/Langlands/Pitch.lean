module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ComparisonInput
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Comparing pitches

The jet motion theorem identifies displacements at each retained prime
by stabilization of level cuts. Thus a comparison of level actions,
even just an inclusion, makes motions compatible.
-/

public section

namespace OAI.NumberTheory.Langlands

theorem WireSys.SubRightAct.TanStab.project
    {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} [R.NeutralTensor] {G H : Type*} [Monoid G] [Monoid H]
    {a : R.wires.SubRightAct G} {b : R.wires.SubRightAct H} {f : G →* H}
    {v : R.Place} {s : R.Specialization v} {e : v.Eval} {z : G}
    (h : a.TanStab s e z) (hle : b.comp f ≤ a) : b.TanStab s e (f z) := by
  intro X p hp
  have he : b.eval (f z) p = _ := hle.2 z hp
  rw [he]
  exact h _ _ (hle.1 hp)

open ArithmeticIntersections Arith FundamentalCurve TimeGroup

variable [SingleLevelActionAPI] [HaveTiltTrick] [Jet.SetupAPI] [Jet.MotionAPI]

namespace ArithmeticIntersections.PrimeMotion.IsLevel

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    (h : m.IsLevel) {p : Nat.Primes}

include h

theorem tanStab_iff_displacement (hp : p ∈ m.retained) (e z) :
    m.D.TanStab (B.P.spec p) e z ↔ z ∈ Subgroup.zpowers (m.alpha p e) := by
  obtain ⟨_, _, ht, hl⟩ := h.exists_witness
  exact (Jet.tanStab_iff_coreStab m.sample m.D
    (fun _ _ => h.sampleAction.D_mem _) (fun _ _ _ _ => h.sampleAction.D_eval ..)
    p e z).trans (Jet.phase_stab hl ht hp e z)

theorem tanStab_displacement (hp : p ∈ m.retained) (e) :
    m.D.TanStab (B.P.spec p) e (m.alpha p e) :=
  (h.tanStab_iff_displacement hp e _).mpr (Subgroup.mem_zpowers _)

theorem displacement_unique (hp : p ∈ m.retained) {e} {z}
    (hs : m.D.TanStab (B.P.spec p) e z) (ht : z.1.toAdd = logPrime p) :
    z = m.alpha p e := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    ((h.tanStab_iff_displacement hp e z).mp hs)
  have hj : (j : ℝ) = 1 :=
    mul_right_cancel₀ (logPrime_pos p).ne' (by simpa [alpha] using ht)
  rw [show j = 1 by exact_mod_cast hj, zpow_one]

end ArithmeticIntersections.PrimeMotion.IsLevel

theorem FundamentalCurve.actionPitch_of_apis : ActionPitchAPI where
  pitch := by
    intro B _ _ G _ _ _ _ _ H _ _ _ _ _ m n f hm hn hf hle p hp hq e
    exact hn.displacement_unique hq ((hm.tanStab_displacement hp e).project hle)
      (congrArg Multiplicative.toAdd (hf.fst _))

end OAI.NumberTheory.Langlands
