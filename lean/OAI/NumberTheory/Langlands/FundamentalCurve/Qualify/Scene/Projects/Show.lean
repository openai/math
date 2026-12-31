module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Projects.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Bar
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction

/-!
# All slot kernels under the label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {s : Scene t C v} {W : R.N}
variable {l : s.ι → (amp t W C).Label G} (p : s.Projects l)
include p

variable [GermAPI] [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]

theorem Projects.shows (ht : (amp t W C).Valid) : s.Shows l := by
  have vld := p.valid ht
  refine ⟨p.rank, ht, vld, ?_⟩
  intro Z g fit
  let K i := (l i).slotK Z.1 Z.2
  let Q (g) := s.Seen Z (tick D W g) (fun i => K i g)
  refine Box.bar_induction (P := Q) ?_ ?_ ?_ fit
  · rw [← closure_subset_iff_isClosed]
    intro f hf
    apply close
    intro ε he
    let cost := fun h : Profile G => t.mult * dist (f ⊓ Z.1.profile) (h ⊓ Z.1.profile)
    have cf : Continuous cost := by unfold cost; fun_prop
    obtain ⟨a, sm, seen⟩ := mem_closure_iff.mp hf _ (isOpen_lt cf continuous_const)
      (show cost f < ε by simpa [cost])
    refine ⟨_, _, seen, ?_, ?_⟩
    · rw [s.δ_tick _ _ inf_le_right inf_le_right, p.rank, mul_one]
      exact sm
    · filter_upwards [vld] with i hl
      refine lt_of_le_of_lt ((hl.slot_laws ht _ _).rdist_le ..) ?_
      rw [s.amp_mult p.rank]
      exact sm
  · intro J le E h
    have cell : Q (Z.1.bar h) := by
      have d := p.showCell Z h.compl
      have c : Z.1.bar h.compl.compl = Z.1.bar h := by
        ext
        simp [bar_value]
      rw [screen, c] at d
      refine d.congr (s.δ_self ..) ?_
      exact vld.mono fun i hl => hl.slot_bar_self ht _ _ h
    have cut : Q J.profile := by
      refine (s.seen_stair Z W J.profile).congr (s.δ_self ..) ?_
      filter_upwards [vld] with i hl
      unfold K
      rw [hl.slot_profile ht _ le, Tape.resG_amplify, stair,
        (Tape.Valid.trivial_label Unit t).slot_profile s.valid _ le]
      exact ((R.exact_leftG _).sub_ker _).symm
    rw [bar_clip _ le h]
    refine (Seen.sup cell cut).congr (s.tick_inf ..) ?_
    exact vld.mono fun _ hl => (hl.slot_laws ht ..).inf ..
  · intro a b _ _ _ ha hb
    refine (Seen.inf ha hb).congr (s.tick_sup ..) ?_
    exact vld.mono fun _ hl => (hl.slot_laws ht ..).sup ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
