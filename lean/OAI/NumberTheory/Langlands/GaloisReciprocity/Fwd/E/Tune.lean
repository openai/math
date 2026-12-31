module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Back
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sample
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.SupplyFrame

/-! Return from both remote sides; completion of pressure. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

private def cost {e : Station P} (y : e.State) (b : Ori) (t : ℝ) :=
  y.term b .low (e.scalar (E.level b) (dial b t))

private lemma bisects {e : Station P} (h : e.Fit) (y : e.State) (b : Ori) (t : ℝ) :
    Bisects (cost y b t) := by
  intro B
  simp only [cost, y.term_probe _ _ _ h]
  rw [add_add_add_comm, Probe.bisects _ h.sound.toSlotLaw _ B]
  ring

variable [PriceAPI] [Realizable] [Auxiliary] [PrimeBalance]

theorem Farm.Pulsed.tuned {f : Farm P U} {y : f.State} (h : f.Pulsed y) (a : f.Healthy) :
    f.Tuned y := by
  have hs : f.Supply := fun d => f.s.supply_cofinite d P.valid.cofin
  refine ⟨h.ground, ?_, ?_⟩
  · intro B hb b t u ht hu r hr
    obtain ⟨C,mid,mini,-,le⟩ := Frame.Mid.mini hb.1 hb.2
      (a.often.mono fun i hi => (bisects hi (y i) b t).sub' (bisects hi (y i) b u))
    ultra at le
    filter_upwards [le, h.mini_probe a mid mini hs b ht hu _ hr]
      with i hi g using hi.trans g
  · intro B hb
    obtain ⟨C,mid,mini,-,le⟩ := Frame.Mid.mini hb.1 hb.2
      (a.often.mono fun i hi => bisects hi (y i) .low 0)
    ultra at le
    filter_upwards [le, h.mini_absolute a mid mini hs] with i hi g using hi.trans g

theorem pressure [Excitation] [Habitat] : Pressure where
  get h := (Excitation.get h).imp fun _ e => e.tuned (Habitat.healthy h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
