module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Cast
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Loop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Complete
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scalar
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make.Origin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon

/-!
# Producing the realization inside the base
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open Cardinal
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]

variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {L : ℝ} {t : Tape B.P L}

variable [GermAPI] [Jet.VisibilityAPI] [Jet.MotionAPI] [Horizon.API]
variable [SpCylAPI] [JetLaw.API] [PNT.PrimeTheorem] [LargeBatteryAPI] [Valise.API]
variable [B.Valid] [SlopeTensor B.R] [B.R.IsDense]

theorem production (phase : Jet.PhaseTheorem)
    (read : ReadsAll B) (hd : IsCover B D)
    (ht : t.Valid) (hf : t.Full) (hc : t.uses ∈ cofinite) :
    Nonempty (Product D t) := by
  obtain ⟨C, ⟨st⟩⟩ := Make.stage hd
  obtain ⟨Λ, ec⟩ := B.exists_ec
  have big := ec.large.cof_gt
  obtain ⟨W, ⟨press⟩⟩ :=
    Press.exists_press ec (aleph0_lt_continuum.trans big) st.unit
  have ph := ht.trivial_phase Unit
  let r : Spring B t := {
    M := PrimeMotion.trivial B.P Unit t.uses
    ph := ph
    full := hf
    keeper := by intro c; rw [c]
    read := read
    slots := (phase hf ph).slots }
  obtain ⟨γ, _⟩ := read.scalar.valid.toIsHorizon.exists_return
    (Ultrafilter.of atTop) (Ultrafilter.of_le _) 1
  have good : γ.Good := ⟨univ, prime_valid B, .of_forall (fun _ => mem_univ _)⟩
  obtain ⟨θ, sync⟩ := Match.synchronize st hd good read
  let v : Sight B.P D :=
    ⟨γ, θ, hd.continuous, good, JetLaw.API.control ht.places ht.sparse γ⟩
  obtain ⟨loop⟩ := Valise.API.loop ec
  obtain ⟨s⟩ := release st r loop v sync.clock big
  exact castScene read hd hf hc st press (v := v) sync s

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
