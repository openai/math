module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TestMeasurements
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueCoordinates
import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.JacobianSpecialization

/-!
# Realization of residue rank data

Use the encoding to construct a program whose flags have the prescribed jet
realizations at the chosen archimedean points.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel LocalJets Calibration Encoding Filter MvPolynomial
open scoped OAI.RingTheory.JetNorm

variable {p n L : ℕ} [Fact p.Prime] {D : IntegralScale}
variable {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L}
variable {T : BoundedJacobianSystem D.clock P.h P.b}
variable {d R : ℕ} (hd : 0 < d) (hdR : d < R)
variable (H : ArithmeticArcs.ControlledArc R P T.f)

local notation "r" => P.filteredTests T.w d R hd hdR

private def pages (i : ℕ) : InterpolationInput r where
  f := T.f i
  g := H.g
  path := H.Xbar i
  divide := H.Q i

private lemma economy : InterpolationInput.ScoreSystem D.clock H.D0 (pages hd hdR H) where
  f j := ⟨T.degree j, T.size j⟩
  g := D.clock.polynomialBounds_const H.g le_rfl
  path j := ⟨⟨(H.cost_Xbar j).degree, (H.cost_Xbar j).norm⟩, (H.cost_Xbar j).clears⟩
  divide j := ⟨⟨(H.cost_Q j).degree, (H.cost_Q j).norm⟩, (H.cost_Q j).clears⟩

private lemma cost : JetPolynomialFamilyBounds H.base (r).encodingShape (fun i => (pages hd hdR H i).jetPolynomials) := by
  intro o k
  have e : H.base.D = H.D0 ^ (R + 1) := funext H.denom
  rw [e]
  exact (economy hd hdR H).jetPolynomialBounds o k

variable [StateSpace.Facts]
variable {s : MeasurementStage (P.job d)}

private def venue {A : Preset H.base} (F : Sprite A s) : DiagramScale r s.clock where
  page i := pages hd hdR H (s.f.n i)
  torusCenters := F.torusCenters
  economy := ⟨_, (economy hd hdR H).along s.f.tendsto⟩
  x := common_x F
  t := common_t F
  t_rate := t_rate F
  ℓ_rate arc := ℓ_rate F arc true arc
  root i := by
    change aeval (fun _ => F.σ i tc) H.g = 0
    let φ := (F.σ i).toAlgHom.restrictScalars ℤ
    calc
      _ = φ (aeval (fun _ => tc) H.g) := (comp_aeval_apply _ φ H.g).symm
      _ = 0 := by rw [H.root, map_zero]
  near := by
    have hx : ∀ᶠ i in s.clock.U, ∀ j,
        ‖F.σ i (P.b (s.f.n i) j)‖ ≤ Real.exp (s.clock.k i ^ (s.clock.a / 100)) :=
      eventually_all.mpr (fun j => (common_x F j).rate.norm_le
        (div_pos s.clock.a_pos (by norm_num)))
    have hy := y_le F (Real.exp ‖tatePeriod‖)
      (show 2 * s.clock.a / 3 < s.clock.a by linarith only [s.clock.a_pos])
      (by linarith only [s.clock.a_pos])
    have h := H.arch (A := ParameterJet r ℂ) Jet.constant Jet.norm_constant_le
    filter_upwards [s.f.tendsto.eventually h, hx, hy] with i hi xi yi
    let t₀ := centeredParameterJet r (F.y i)
    have ht : ‖t₀‖ ≤ Real.exp (-(s.clock.k i ^ (2 * s.clock.a / 3))) :=
      (Jet.norm_expCoordinate_le _ tatePeriod (fun _ => F.y i) ()).trans yi
    obtain ⟨W, hW, hn⟩ := hi (F.σ i) xi t₀ ht
    have e : Jet.constant t₀ = F.y i := Jet.constant_expCoordinate ..
    rw [e] at hn
    exact ⟨⟨W, hW⟩, hn⟩

public theorem exists_program_residueRealization (coder : JetRealization) :
    ∃ g : TwoStageEncoding H.base (r).encodingShape,
      ∀ (s : MeasurementStage (P.job d)) (F : Sprite g.preset s),
        ∃ (v : DiagramScale r s.clock) (S : ResidueRealization v s.s),
          (∀ a, ContactJetData.Maps (moderatePlace s.S) (v.contactJetData false) a → Jet.HasTangentCorankBound (P.h - 1) a.G) ∧
          ∀ E arc, (g.profile E F arc).act.coor = S.coor arc := by
  obtain ⟨g, hg⟩ := coder _ _ _ (cost hd hdR H)
  refine ⟨g, ?_⟩
  intro s F
  let S : ResidueRealization (venue hd hdR H F) s.s :=
    { mem := s.s_mem
      L := fun arc i => (r).shape.lifts (g.code (s.f.n i) arc) ((F.torusCenters i).ℓ arc true arc)
      low := fun _ _ => (r).shape.low_lifts _ _
      effect := fun arc => by
        filter_upwards [s.f.tendsto.eventually hg, F.exists_regularSplit] with i hi bi
        exact hi s.s s.s_mem (F.σ i) (F.u i) (F.y i) bi arc }
  refine ⟨_, S, ?_, fun _ _ => rfl⟩
  intro a ha
  exact T.specialize_jets F _ a.G ha.G

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
