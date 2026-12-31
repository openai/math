module

public import OAI.NumberTheory.Langlands.LMS.Stage.Stabilize
public import OAI.NumberTheory.Langlands.LMS.Stage.Candidate.Ultra
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.LMS.Stage.Hull
import OAI.NumberTheory.Langlands.LMS.Stage.Candidate.Gauss
import OAI.NumberTheory.Langlands.LMS.Stage.Candidate.Compact
import OAI.NumberTheory.Langlands.LMS.GaussMix
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixLimit
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixTransport

/-!
# Gaussian mixing after positive saturation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage
open Filter

variable {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n}

def SpectatorInput : Prop :=
  ∀ {B : ℕ → Ac.{0}} [∀ i, Tensor (B i)] [∀ i, Rows (B i)]
    {D : Ac.{0}} [Tensor D] [Rows D] {R : Row.Limit UFrame.omega.ultra B D},
    R.Full → HasSpectators D

private lemma extend_mixes {k : Candidate S} (H : Hull k) (c : Candidate k.T)
    (hm : c.j.Mixes) : (H.extend _ c.adm).Mixes := by
  intro A m
  let K := k.extend _ c.adm
  let X := {x : K.Pt .gen A // (H.extend _ c.adm).Named .gen x}
  choose y hy he using fun x : X => (H.extend_named _ c.adm .gen x.val).mp x.property
  have e : (fun x : X => x.val) = fun x => c.j.map .gen (y x) :=
    funext fun x => (he x).symm
  rw [e]
  refine (hm (k.row A) m).precomp (fun x => ⟨y x, (hy x).centered⟩) (fun x z => ?_)
  change dist (y x) (y z) = _
  rw [← c.j.dist_map .gen (hy x).centered (hy z).centered, he, he]
  rfl

variable [Row.LimitTheory.{0}] [HaveUltra.{0,0}] [DyadicKMAPI.{0}] [Rack.LimitAPI]
  [HaveRuler.{0,0}] (conv : ConvolutionAPI.{0})
include conv


/-- Second round of doublings after the Gaussian jump:
gain dyadic tuple mixers one level at a time. -/
private lemma partial_mixes (S : Stage C n) (d : ℕ) :
    ∃ k : Candidate S, ∀ A m, m ≤ d →
      DyadicMix 1 (fun x : {x : S.G A // S.G.Centered x} => k.j.map .gen x.val) m := by
  induction d with
  | zero =>
    obtain ⟨k, hk⟩ := Candidate.gaussian conv S
    refine ⟨k, fun A m hm => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hm
    refine DyadicMix.at_zero.mpr ⟨fun x y => ?_, fun x => hk x.property⟩
    rw [one_mul, k.j.dist_map .gen x.property y.property]
    rfl
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨T, ⟨r⟩⟩ := HaveRuler.exists_ruler k.T _ halfScale_pos
    refine ⟨k.extend _ r.admissible_replicate, ?_⟩
    intro A m hm
    cases m with
    | zero =>
      exact (hk A 0 (Nat.zero_le d)).postcomp r.gen.repeatSq
        (fun _ _ hx hy => r.gen.dist_repeatSq hx.centered hy.centered)
        (fun _ hx => r.gen.gaussian_apply _
          (hx.mul ((conv k.T.G).mpr inferInstance) hx))
    | succ m =>
      have h := (hk A m (Nat.le_of_succ_le_succ hm)).resize r.gen
      rw [halfScale_sq, mul_one] at h
      exact h.square ((conv T.G).mpr inferInstance) _ (.refl _) (fun x => by
        rw [T.G.act_refl, ← r.gen.map_mul]; rfl)

variable [HaveStabilize.{0,0}] (spec : SpectatorInput) (framed : FramedPreserves)
include spec framed

theorem stable_mixes (S : Stage C n) :
    ∃ k : Candidate S, k.T.Stable ∧ (∀ A, (k.row A).dim = 1) ∧ k.j.Mixes := by
  choose ks hk using partial_mixes conv S
  let : (UFrame.mk UFrame.omega.ultra).CI := inferInstanceAs UFrame.omega.CI
  obtain ⟨k, ⟨U⟩⟩ := Candidate.exists_ul UFrame.omega.ultra ks
  refine stable_mixed framed k (spec U.full) U.track.dim ?_
  intro A m
  exact DyadicMix.ultra_fixed (U.L.gen.row (U.track.row A))
    (fun i x => (ks i).j.map .gen x.val) (fun x => (U.seed .gen x.property).rep)
    ((eventually_ge_atTop m).filter_mono UFrame.omega_le_atTop |>.mono fun i => hk i A m)

theorem hull_proof [JTheory.{0}] : GaussianHullTheorem := by
  intro V n C _ _ S
  obtain ⟨k, ⟨H⟩⟩ := tests_hull (Candidate.compact S)
  obtain ⟨c, hst, hd, hm⟩ := stable_mixes conv spec framed k.T
  exact ⟨k.extend _ c.adm, hst, fun A => hd (k.row A), _, extend_mixes H c hm⟩

end OAI.NumberTheory.Langlands.LMS.Stage
