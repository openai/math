module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Frame
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Note
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Rest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
open Clarina
open scoped NNReal

variable (v : Spot K none) (h : v.deg = 2)

lemma frame_ψ (x : v.F) : v.ψ x = e (v.cplx h x) := v.ψ_cplx ..

abbrev project := GL2.map (v.cplx h).toRingHom

@[fun_prop] lemma continuous_project : Continuous (project v h) :=
  GL2.continuous_map (v.cplx_isometry h).continuous

lemma project_det (g : GL2 v.F) :
    v.cplx h (det g : v.F) = (det (project v h g) : ℂ) := by
  rw [project,det_map]; rfl

lemma frame_sign (u : v.F) (g : GL2 v.F) (x : t.J v) :
    v.ψ (u * t.q v x / (det g : v.F)) =
      e (v.cplx h u * ((t.frame v h x).1 * (t.frame v h x).2) /
        (det (project v h g) : ℂ)) := by
  rw [frame_ψ v h,map_div₀,map_mul,frame_q,project_det]

private lemma frame_whirl {c : ℝ≥0} (hc : (t.breath v).map (t.frame v h) = c • volume)
    (f : ℂ × ℂ → ℂ) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g) (fun x => f (t.frame v h x)) y = c • ∫ z : ℂ × ℂ,
      e (-((t.frame v h y).1 * z.2 + (t.frame v h y).2 * z.1)
         / (det (project v h g) : ℂ)) * f z := by
  rw [← integral_smul_nnreal_measure, ← hc,(t.frame_emb v h).measurableEmbedding.integral_map,
    whirl_def]
  simp only [ping_def, frame_ψ v h,map_div₀,map_neg,frame_cross,project_det]

@[no_expose] def clarina : t.Note v where
  play g x := tone (project v h g) (t.frame v h x)
  cont := continuous_tone ((continuous_project v h).comp continuous_fst)
    ((t.continuous_frame v h).comp continuous_snd)
  integrable g := by
    obtain ⟨c,hc⟩ := t.frame_vol v h
    change Integrable (tone (project v h g) ∘ t.frame v h) _
    refine (t.frame_emb v h).measurableEmbedding.integrable_map_iff.mp ?_
    rw [hc]
    exact (integrable_tone _).smul_measure_nnreal
  play_diagA u g x := by rw [project,map_mul,map_diagA,tone_diagA]
  play_upper u g x := by
    rw [t.frame_sign v h,project,map_mul,map_upper,tone_upper]
    rfl
  play_lower u g y := by
    obtain ⟨c,hc⟩ := t.frame_vol v h
    rw [frame_whirl t v h hc, frame_whirl t v h hc,t.frame_sign v h,map_neg,
        project,map_mul,map_lower,tone_lower,mul_smul_comm]
    rfl
  nonneg x := by rw [map_one]; exact (tone_one _).le
  pos := by rw [map_one]; exact tone_one _

lemma clarina_play (g : GL2 v.F) (x : t.J v) :
    (t.clarina v h).play g x = tone (project v h g) (t.frame v h x) := by rfl

lemma clarina_rapid {S : Set (GL2 v.F)} (hc : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ S, ∀ x, ‖x‖^n * ‖(t.clarina v h).play g x‖ ≤ C := by
  obtain ⟨C,hC,b⟩ := rapid (hc.image (continuous_project v h)) n
  refine ⟨C,hC,fun g hg x => ?_⟩
  rw [clarina_play,← t.frame_norm v h x]
  exact b _ ⟨g,hg,rfl⟩ _

abbrev pull := GL2.map (v.cplx h).symm.toRingHom

@[fun_prop] lemma continuous_pull : Continuous (pull v h) := by
  apply GL2.continuous_map
  apply (v.cplx_isometry h).isEmbedding.continuous_iff.mpr
  change Continuous (fun z => v.cplx h ((v.cplx h).symm z))
  simp; exact continuous_id

lemma project_pull (k : GL2 ℂ) : project v h (pull v h k) = k := by
  ext <;> simp [project,pull]

lemma clarina_shift :
    ∃ U : GL2 ℂ → (t.J v)ˣ, Continuous U ∧
      (∀ k, t.qU v (U k) = det (pull v h k)) ∧
      ∀ D : Amp (GL2 ℂ), Quiet D → ∀ g x,
        D (fun k => (t.clarina v h).play (g * pull v h k) ((U k : t.J v) * x)) = 0 := by
  obtain ⟨U,c,r⟩ := t.frame_shift v h
  refine ⟨fun k => U (det k), by fun_prop, fun k => ?_, fun D hd g x => ?_⟩
  · refine Units.ext ((v.cplx h).injective ?_)
    change (v.cplx h) (t.q v _) = _
    rw [frame_q,r,project_det,project_pull]
    exact mul_one _
  · simp only [clarina_play,map_mul,project_pull,r]
    obtain ⟨a,b⟩ := t.frame v h x
    simp only [Prod.mk_mul_mk,one_mul]
    exact hd.tone_zero _ _ _

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
