module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordWard
public import OAI.NumberTheory.Langlands.Recording.Shear
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Family
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording Polar

private lemma tiny {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ∃ z : ℝ, 0 < z ∧ x * z ≤ y := by
  refine ⟨y / (x+1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

private lemma tiny_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ∃ z : ℝ, 0 < z ∧ x * √z ≤ y := by
  obtain ⟨z,hz,h⟩ := tiny hx hy
  exact ⟨z^2, by positivity, by rwa [Real.sqrt_sq hz.le]⟩

private lemma permit_threshold [HasDy] {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N, ∃ w : ℝ, 0 < w ∧
      ∀ {I : Type} [Finite I] {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
        [TensorMeasured D] [QLinear D] [Flex D]
        {m : Motion I D} {A : Room I D} {δ : ℝ} (k : ℕ),
        0 ≤ δ → (k + 1 : ℝ) * δ ≤ w → m.Good M δ → A.Pos →
        Permit m A η N k μ := by
  obtain ⟨η,hη,h⟩ := tiny_sqrt (show 0 ≤ 10*M by positivity) (show 0 < μ/2 by positivity)
  have hh : μ/2 + 10*M*√η ≤ μ := by linarith
  refine ⟨η,hη,fun N => ?_⟩
  obtain ⟨w,hw,e⟩ := HasDy.selector_family M (μ/2) hM (by positivity) N
  refine ⟨w,hw,?_⟩
  intro I _ D _ _ _ _ _ _ m A δ k hδ hk hm ha K _ R hr
  obtain ⟨b,hb,f⟩ := e k hδ hk hm R ha hη.le hr
  refine ⟨b,hb,fun i => ?_⟩
  obtain ⟨p,q,hp,hq,hpq⟩ := f i
  exact ⟨p,q,hp.trans hh,hq.trans hh,hpq⟩

public theorem ward [HasDy] [HasShear] : Ward := by
  intro M ε hM hε
  obtain ⟨ρ,hρ,hr⟩ := tiny_sqrt hM (show 0 < ε/6 by positivity)
  obtain ⟨n,hn⟩ := polarize M ρ hM hρ
  obtain ⟨μ,hμ,hfee⟩ := tiny (rate_pos (n+2)).le (show 0 < ε/6 by positivity)
  obtain ⟨η,hη,h⟩ := permit_threshold hM hμ
  refine ⟨n,η,hη,fun N => ?_⟩
  obtain ⟨w,hw,hw'⟩ := h N
  refine ⟨w,hw,?_⟩
  intro E _ J _ T F H r v hc ht hT hX
  obtain ⟨B,_,_,p,hB,ms,thin⟩ := hn hc ht (capacity v r) hT
    (le_trans (sub_le_self _ (r.sb_nonneg _)) ((r.sb_le _).trans hX))
  obtain ⟨o,hp⟩ := bins_order p
  refine ⟨o,?_⟩
  intro P cost hz trim I _ D _ _ _ _ _ _ A m δ L k hδ hk hL hLM hm ha G ex lenG u req
  have hm' : m.Good M δ := {hm with
    support := fun A f ε he hA hs => (hm.support A f ε he hA hs).trans
      (mul_le_mul_of_nonneg_right hLM (Real.sqrt_nonneg _))}
  refine read_ready hp hB ms hc ht hρ.le hz (fun i j =>
    (ready_raw v trim thin).on (ex i j) zero_le_one (by simp [lenG]) (u i j))
    (hw' k hδ hk hm' ha) req ha hm hL hμ.le ?_
  linarith only [hfee, (mul_le_mul_of_nonneg_right hLM (Real.sqrt_nonneg ρ)).trans hr]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
