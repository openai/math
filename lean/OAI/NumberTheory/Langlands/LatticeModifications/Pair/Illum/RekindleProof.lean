module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rekindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chain
import OAI.NumberTheory.Langlands.PairTransport

/-! # Certification via actual deformations -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT
variable [Serre.Available.{0}] [Db.Law]

section
variable {I : Type} {U : UFrame I} {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
    {d : O.Acc} {k : Camera e g} {P : Price O.C}

lemma duets {V} {L} {χ : O.C → ℝ} {ψ : I → O.C → ℝ}
    (r : Rekindling (k.showpiece.action.restrict (U.rankedDiagT f.H)) P V)
    (p : Beckons d (fun _ => P.Z) P.Z) (h : ∀ i, ψ i ∈ V) (pos : 0 < L)
    (b : ∀ i, Bound P (ψ i) L) (beck : Beckons d ψ χ) :
    Duo d k P χ (100 * L) := by
  let c := (100 * L)⁻¹
  have e : |c| * L = 1/100 := by dsimp [c]; rw [abs_of_pos (by positivity)]; field_simp
  refine ⟨fun X => (P.Z X).re + c * χ X, fun X => (P.Z X).re + 0,
    ⟨_, fun i => r _ (V.smul_mem c (h i)) ?_, ?_⟩,
    ⟨_, fun _ => r _ V.zero_mem ?_, ?_⟩, ?_⟩
  · simpa only [e] using (b i).smul c
  · exact fun X Y t => ((Complex.continuous_re.tendsto _).comp (p X Y t)).add
      ((beck X Y t).const_mul c)
  · intro X
    simpa only [Pi.zero_apply, abs_zero] using
      mul_nonneg (show 0 ≤ (1:ℝ)/100 by norm_num) (P.mass_nonneg X)
  · exact fun X Y t => ((Complex.continuous_re.tendsto _).comp (p X Y t)).add_const _
  · funext X
    simp only [Pi.smul_apply, Pi.sub_apply, add_zero, add_sub_cancel_left]
    exact (mul_inv_cancel_left₀ (by positivity) _).symm

end

public theorem rekindle [Law.Calc] [Price.Deformation]
    (s : ∀ {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N],
      Law.JoinPrinciple N → LocalAPI N) :
    Rekindle where
  duo := by
    intro I U f F m O g e d k N _ _ _ _ _ j z ψ χ L live greet hc hz P cp p hadm pos b beck
    obtain ⟨reg, light⟩ := live greet k
    have r : Rekindling (k.showpiece.action.restrict (U.rankedDiagT f.H)) P
        (dir (k.invite j) P) := by
      intro x mem bound
      have := s greet.join
      obtain ⟨Q, err, disp, m, probe, h⟩ :=
        ignitePlus_perturb reg (light z hz) cp mem (vector_of_dir mem).charge bound
      refine ⟨Q, err, disp, m, Probe.hc ?_ hc, h⟩
      rw [restrict_restrict]
      exact probe
    exact ⟨duets r p (fun i => (hadm i).1) pos
        (fun i X => (Complex.abs_re_le_norm _).trans (b i X))
        (fun X Y t => (Complex.continuous_re.tendsto _).comp (beck X Y t)),
      duets r p (fun i => (hadm i).2) pos
        (fun i X => (Complex.abs_im_le_norm _).trans (b i X))
        (fun X Y t => (Complex.continuous_im.tendsto _).comp (beck X Y t))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
