module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkings
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanLimit
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PadicMarking
import OAI.FieldTheory.RootsOfUnity
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.SheetLogarithms

/-!
# Existence of simultaneous root markings

Choose compatible logarithms and normalize the exponents of roots of
unity. This produces the prescribed local comparisons and archimedean
limit together.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter Polylogarithm OAI.NumberTheory.Transcendence.Schanuel ThermalPrice
open scoped Topology

section Steering

private def usePrincipalLog {n : ℕ} (arc : Bool) : ThetaLimit n → Bool
  | .x _ => arc
  | _ => false

private def normalizedBranchLog (main : Bool) (z x : ℂ) : ℂ :=
  if main then Complex.log x / tatePeriod
  else Complex.log z / tatePeriod + Complex.log (x / z) / tatePeriod

private lemma tendsto_normalizedBranchLog (main) {z : ℂ} (hz : z ≠ 0) (hm : main = true → z ∈ Complex.slitPlane)
    {x : ℕ → ℂ} (h : Tendsto x OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 z)) :
    Tendsto (fun k => normalizedBranchLog main z (x k)) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (Complex.log z / tatePeriod)) := by
  cases main
  · have r := h.div_const z
    rw [div_self hz] at r
    have c := ((r.clog Complex.one_mem_slitPlane).div_const tatePeriod).const_add
      (Complex.log z / tatePeriod)
    rw [Complex.log_one, zero_div, add_zero] at c
    exact c
  exact (h.clog (hm rfl)).div_const _

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N : ℕ}

private def rootPhase (M : Marks A i N) (S : Shot) (arc : Bool) (q : ThetaLimit n) (log : ℂ) : ZMod N :=
  if usePrincipalLog arc q then 0
  else OAI.FieldTheory.rootOffset N (spin (1/N)) (spin (log / N)) (M.root arc S q)

private lemma eq_rootPhase_pow_mul [NeZero N] (M : Marks A i N) {S : Shot} {s}
    (arch : ∀ x, S.v.abv x = ‖x‖) (ready : Ready A i N S s)
    (arc : Bool) (q : ThetaLimit n) {w : ℂ} (hw : w ≠ 0) :
    let log := normalizedBranchLog (usePrincipalLog arc q) w (A.center i N S arc q)
    M.root arc S q = spin (1/N) ^ (rootPhase M S arc q log).val * spin (log/N) := by
  dsimp only
  by_cases h : usePrincipalLog arc q = true
  · rw [rootPhase, ite_eq_left h, ZMod.val_zero, pow_zero, one_mul, normalizedBranchLog, ite_eq_left h, spin,
      ← mul_div_assoc, mul_div_cancel₀ _ tatePeriod_ne_zero]
    cases q with
    | x j =>
      have eq : arc = true := h
      subst arc
      exact (ready.branch M j).arch arch
    | _ => cases h
  rw [rootPhase, ite_eq_right h]
  apply OAI.FieldTheory.eq_rootOffset_pow_mul (spin_primitive _) (spin_ne _)
  rw [ready.root, spin_div_pow, normalizedBranchLog, ite_eq_right h, spin_add, spin_log hw,
    spin_log (div_ne_zero (ready.ne arc q) hw), mul_div_cancel₀ _ hw]

end Steering

section

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
variable [Fact L.Prime] (b : MarkedCover A s u)

private lemma exists_primitiveRoot_exponents (i : s.f.I) :
    ∃ χ : (MatrixModels.R L (s.band i))ˣ, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, let m := s.f.n i
      s.f.σ i () k (b.mark m).ζ =
        spin (1 / s.rootsOfUnityOrder L m) ^ (χ : MatrixModels.R L (s.band i)).val := by
  apply Ultrafilter.eventually_exists_iff.mp
  refine .of_forall fun k => ?_
  obtain ⟨j, hj, cop, eq⟩ := (spin_primitive _).isPrimitiveRoot_iff.mp
    ((b.mark (s.f.n i)).ζ_prim.map_of_injective (s.f.σ i () k).injective)
  refine ⟨ZMod.unitOfCoprime j cop, ?_⟩
  change _ = _ ^ (j : ZMod (s.rootsOfUnityOrder L (s.f.n i))).val
  rw [ZMod.val_natCast_of_lt hj, eq]

include b in
private theorem nonempty_simultaneousMarkings : Nonempty (SimultaneousMarking A s u) := by
  choose χ phase using exists_primitiveRoot_exponents b
  choose shift support loc_mark short adapt using b.shifts
  obtain ⟨F, lim⟩ := b.portrait
  let logs (arc) (i) (k) (q) :=
    normalizedBranchLog (usePrincipalLog arc q) ((F.torusCenters i).q arc false false q)
      (A.center (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (b.screen.shot i k) arc q)
  have have_colors (i) : ∃ c : Bool → ThetaLimit n → MatrixModels.R L (s.band i),
      ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, c = fun arc q =>
        rootPhase (b.mark (s.f.n i)) (b.screen.shot i k) arc q (logs arc i k q) :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  choose colors hc using have_colors
  refine ⟨{
    sprite := F
    mark := b.mark
    screen := b.screen
    charge := b.charge
    logs := logs
    drift := ?_
    χ := χ
    phase := .of_forall phase
    shade := fun arc i => colors i arc
    shade_x := ?_
    arch_mark := ?_
    shift := shift
    shift_support := support
    loc_mark := loc_mark
    short := short
    adapt := adapt
    rootsOfUnityOrder := b.towers.mono fun _ h => h.le
    budget := stage_budget A s
    arch_good := b.arch.mono fun _ hi => hi.mono fun _ hk => hk.good _
    loc_good := fun α => (b.loc α).mono fun _ h =>
      .of_forall fun k arc a => (h k a).good _ arc }⟩
  · filter_upwards [lim, F.exists_regularSplit] with i hi br arc
    refine tendsto_pi_nhds.mpr fun q => tendsto_normalizedBranchLog _ (br.ne _ _ _ _) (fun h => ?_) (hi.1 arc q)
    cases q with
    | x j => rw [show arc = true from h]; exact hi.2 j
    | _ => cases h
  · intro i j
    obtain ⟨k, hk⟩ := (hc i).exists
    rw [hk]
    rfl
  · filter_upwards [b.arch, F.exists_regularSplit] with i hi br
    filter_upwards [hi, hc i] with k hk col arc q
    rw [col]
    exact eq_rootPhase_pow_mul _ (fun _ => rfl) hk arc q (br.ne _ _ _ _)

end

public theorem HasSimultaneousMarkings.holds : HasSimultaneousMarkings := by
  intro _ _ p n L _ _ hne D z t tc P B d A s u easy lights
  obtain ⟨b⟩ := exists_specialization (s := s) A hne easy lights
  exact nonempty_simultaneousMarkings b

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
