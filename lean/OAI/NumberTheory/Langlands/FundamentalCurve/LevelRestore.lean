module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseRestoreAPI.RestoreAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SameGerms.SampleCongruent
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-!
# Restoring a phase on a given motion by core comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

open Jet

variable [MotionAPI] [SetupAPI]
variable {R : Arith} [R.Ambient] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {r : ℝ} {t : Tape P r} {l : t.Label G} {m n : PrimeMotion P G}

theorem phase_of_stab_le
    (hn : n.IsLevel) (hl : l.Phase m) (hf : t.Full) (hs : n.retained ⊆ t.uses)
    (fst : ∀ p e z, CoreStab m.sample p e z → CoreStab n.sample p e z) :
    l.Phase n := by
  refine ⟨⟨hl.tape,hn.valid,hl.label,hl.separation,hs,?_⟩,hn.horizon⟩
  intro p hp
  obtain ⟨_,_,hf',hn'⟩ := hn.exists_witness
  have stab (e z) (h : CoreStab m.sample p e z) :=
    (phase_stab hn' hf' hp e z).mp (fst _ _ _ h)
  have hv (e) : CoreVisible m.sample p e := by
    intro g hg
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (stab _ _ hg)
    have he : (j : ℝ) * logPrime p = 0 := by
      simpa [pitch] using congrArg (fun z => z.1.toAdd) hj
    have : j = 0 := by exact_mod_cast (mul_eq_zero.mp he).resolve_right (logPrime_pos p).ne'
    subst j
    simpa using congrArg Prod.snd hj.symm
  have hu := MotionAPI.motion hl.jetSetup hf
  obtain ⟨k,-,hk⟩ := hu.restore (hs hp) hv
  have eq : n.h p = k := by
    funext e
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (stab e (pitch p (k e))
      ((hu.local_iff (hs hp) hk e _).mpr (Subgroup.mem_zpowers _)))
    have he : (j : ℝ) * logPrime p = 1 * logPrime p := by
      simpa [pitch] using congrArg (fun z => z.1.toAdd) hj
    have : j = 1 := by exact_mod_cast mul_right_cancel₀ (logPrime_pos p).ne' he
    subst j
    simpa [pitch] using congrArg Prod.snd hj
  exact eq.symm ▸ hk

theorem phaseRestoreAPI [Arith.HaveTiltTrick] : PhaseRestoreAPI where
  phase_of_transition_id {B _ G _ _ _ _ _ r t l m n} h hm hn hl hf hs := by
    have sg : m.sample.SameGerms n.sample := {
      selected γ := iff_of_true (m.selected_of_sparse hm.retained_mem γ)
        (n.selected_of_sparse hn.retained_mem γ)
      theta := PrimeMotion.Transition.theta_map (f := .id G) h }
    refine phase_of_stab_le hn hl hf hs (fun p e z h' C Y hY => ?_)
    rw [← sg.core C] at hY
    rw [← sg.act C]
    exact h' C Y hY

theorem phase_of_le [CoreAPI]
    (hn : n.IsLevel) (hl : l.Phase m) (hf : t.Full) (hs : n.retained ⊆ t.uses)
    (hle : n.D ≤ m.D) :
    l.Phase n := by
  obtain ⟨_,_,_,hn'⟩ := hn.exists_witness
  refine phase_of_stab_le hn hl hf hs ?_
  intro p e z
  have iff (a : PrimeMotion P G) (ha : a.sample.Action) :=
    tanStab_iff_coreStab a.sample a.D (fun _ => ha.D_mem)
      (fun _ x _ t => ha.D_eval t x) p e z
  rw [← iff m hl.jetSetup.good.sample.action, ← iff n hn'.jetSetup.good.sample.action]
  intro h X Y hY
  rw [hle.2 z hY]
  exact h X Y (hle.1 hY)

end OAI.NumberTheory.Langlands.FundamentalCurve
