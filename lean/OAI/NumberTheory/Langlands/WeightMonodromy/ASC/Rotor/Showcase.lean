module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Craft
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Orchestra
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.GlobalLift.GlobalAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWire
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Performance
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Tuning
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksCredible
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Spangle

/-! # Rotor factory from daylight -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open ArithmeticIntersections Arith GaloisReciprocity
open Mixed Meters Winding EN Passive _root_.Filter

/-- The Light input, including physical activation on aggregate prime sites. -/
def Glare [HaveSun] : Prop :=
  ∀ (B : Base) [B.Valid] (T : PlaceTower),
    ∃ (s : Spindle B.R) (fl : Flow B s)
      (N : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky finiteKit B.R) (G : GLift N)
      (M : Sky.Screen B N (Physical.script T)),
      s.Valid B.pal Set.univ 1 ∧ fl.Good T ∧ G.Good ∧
      M.Valid Set.univ Physical.rate 1 ∧
      Marking.Joint (fl.marking T ⊔ M.mark G Physical.stencil) ∧
      ∀ p, (Physical.model (M.prime p)).Valid 1

private theorem pair_sites {ℓ : ℕ} [h : Fact ℓ.Prime] (B : Base) [B.Valid] :
    ∃ p : Bool → Nat.Primes, Distinct (ends B p) ∧ (p false).val = ℓ := by
  let a : Nat.Primes := ⟨ℓ, h.out⟩
  obtain ⟨b, ne⟩ := exists_ne a
  refine ⟨fun i => if i then b else a, ?_, rfl⟩
  intro i j hij
  apply B.coprime_prime
  cases i <;> cases j <;> simp_all [Ne.symm]

private theorem lobby_cofinite (B : Base) [B.Valid] (p : Bool → Nat.Primes) :
    ∀ᶠ q in cofinite, B.prime q ∈ lobby B p := by
  filter_upwards [show (Set.range p)ᶜ ∈ cofinite from
    mem_cofinite.mpr (by rw [compl_compl]; exact Set.finite_range p)] with q h
  exact fun i => B.coprime_prime (fun e => h ⟨i, e.symm⟩)

variable [HaveSun]

private theorem credit {B : Base} [B.Valid] [Ambient B.R] {v : B.R.Place} {l : Halo v}
    (g : Glow v.canSun l) : Drum.Credible v.canSpec l := by
  intro X _ z
  have eq : (fun u => l.value X u z) = v.canSun.ticks X z := funext (fun u => g X u z)
  rw [eq]
  exact v.canSpec.credible_ticks X z

open ZpMatRep

theorem showcase [PeriodRings] [Lift.GlobalLift]
    [RedBounds] [PNT.PDiffLaws] [ChargeTensorAPI]
    [LMS.JTheory.{0}] [HaveMinimize] [FlagLayerTheorem.{0}]
    [SensorAPI] [EmJointTheorem] [WindPayAPI] [WindCostAPI]
    [KernelDiffAPI] [ShelfAPI] [SpindleWireAPI]
    (kit : ∀ B : Base, B.Valid → FormComplete B.R ∧ B.R.Excess)
    (light : Glare) : Craft := by
  intro B valid ambient ℓ _ X
  obtain ⟨form, excess⟩ := kit B valid
  obtain ⟨T⟩ := (inferInstance : Nonempty PlaceTower)
  obtain ⟨s, fl, N, G, M, hs, hf, good, vm, joint, phys⟩ := light B T
  obtain ⟨p, hp, coeff⟩ := pair_sites (ℓ := ℓ) B

  choose l glow using (fun i => exists_glow (ends B p i))
  have unit : ∀ i, (ends B p i).weight = 1 := fun _ => B.weight_prime _
  have hc := G.valid_weather vm.rate_eq
  refine ⟨s, lobby B p, _, (G.regs 1).mount, G.weather, hs, lobby_cofinite B p,
    (G.regs 1).valid_mount, hc, ?_⟩
  refine performance hs hp (fun i => (glow i).stitches (unit i))
    (credit (B := B) (glow false)) (G.regs 1).valid_mount (breeze hc) coeff
    (fun hw K => SpindleWireAPI.spindleWire hs hw K)
    (fun _ d => d.stable _) ?_
  exact orchestra G glow hs hf vm (phys _) joint hp unit
    ⟨X.geom.isContinuous, X.geom.finitelyRamified,
      Lift.GlobalLift.interpolate X.ρ X.geom X.eff⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
