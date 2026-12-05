module
public import OAI.Yamabe.Uhlenbeck.RadialEstimatesDefs
import OAI.Yamabe.Uhlenbeck.GaugeCommutators
import OAI.Yamabe.Uhlenbeck.RadialFormula
import OAI.Yamabe.Uhlenbeck.RadialEuler

namespace OAI

/-! Uniform estimates in radial gauge on bounded star domains,
from bounds on covariant jets of curvature and fields. -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.RadialGauge

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [CompactSpace G]
  {I : Type} {l : Filter I} {P : I → Bundle E4 G} {A : I → Connection E4 G}
  {g : I → E4 → G} {s : Set E4} {c : E4}

private noncomputable def encoded (g : I → E4 → G) (ρ : G →G (V ≃L[ℝ] V))
    (v : I → E4 → V) (i : I) (x : E4) :=
  ρ ((g i x)⁻¹) (v i x)

/-- Induction hypothesis, phrased to apply equally to curvature, given fields, and
their covariant derivatives. -/
private def Fields (l : Filter I) (P : I → Bundle E4 G) (A : I → Connection E4 G)
    (g : I → E4 → G) (s : Set E4) (n : ℕ) : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ρ : G →G (W ≃L[ℝ] W)} {v : I → E4 → W},
    (∀ᶠ i in l, SmoothSection (P i) ρ (v i) s) → BoundedCovariantJets l P A ρ v s →
    BoundedDerivatives l s n (encoded g ρ v)

private def GaugePotentials (l : Filter I) (P : I → Bundle E4 G) (A : I → Connection E4 G)
    (g : I → E4 → G) (s : Set E4) (n : ℕ) : Prop :=
  ∀ a : E4, BoundedDerivatives l s n (fun i x => (P i).potential (g i) (A i) x a)

omit [CompactSpace G] in
private theorem jet_dv {ρ : G →G (V ≃L[ℝ] V)} {v : I → E4 → V}
    (h : BoundedCovariantJets l P A ρ v s) (j : Fin 4) :
    BoundedCovariantJets l P A ρ (fun i => dv (P i) (A i) ρ j (v i)) s := by
  intro w
  simpa only [covariantJet_append, covariantJet_cons, covariantJet_nil] using h (w ++ [j])

section

variable (hs : IsOpen s) (hn : ∀ᶠ i in l, RegularConnection (P i) (A i) s)
  (hg : ∀ᶠ i in l, IsRadial (P i) (A i) c (g i) s) {n : ℕ}

include hs hn hg

private theorem fields_zero : Fields l P A g s 0 := by
  intro W _ _ _ ρ v hv hJ
  refine .mk_zero hs ?_ ?_
  · filter_upwards [hn, hg, hv] with i hni hgi hvi
    exact hvi.framed_smooth hni hgi.frame
  · obtain ⟨K, hK⟩ := hJ []
    let L (a : G) := (ρ a).toContinuousLinearMap
    have hL : Continuous L := continuous_cle_coe.comp ρ.continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
    have hC0 := (norm_nonneg (L 1)).trans (hC _ (mem_univ _))
    refine ⟨C * K, hK.mono fun i hi x hx => ?_⟩
    exact ((L ((g i x)⁻¹)).le_of_opNorm_le (hC _ (mem_univ _)) (v i x)).trans
      (mul_le_mul_of_nonneg_left (hi x hx) hC0)

omit [CompactSpace G] in
/-- Potentials and fields through order n give fields through order n+1,
by differentiating once. -/
private theorem fields_succ (fields : Fields l P A g s n) (pots : GaugePotentials l P A g s n) :
    Fields l P A g s (n + 1) := by
  intro W _ _ _ ρ v hv hJ
  have h := fields hv hJ
  refine (h.of_le (Nat.zero_le _)).of_deriv (BoundedDerivatives.of_apply hs E4.basis.toBasis ?_)
  intro j
  have hd : ∀ᶠ i in l, SmoothSection (P i) ρ (dv (P i) (A i) ρ j (v i)) s := by
    filter_upwards [hn, hv] with _ hni hvi
    exact hvi.dv_sec hni j
  refine ((fields hd (jet_dv hJ j)).sub ((pots (E4.basis j)).bilinear h ρ.dLie)).congr ?_
  filter_upwards [hn, hg, hv] with i hni hgi hvi x hx
  exact (eq_sub_iff_add_eq).mpr (covariantDeriv_framed hni hvi hgi.frame hx (E4.basis j)).symm

variable (hb : Bornology.IsBounded s) (hF : CurvatureBounds l P A s)

include hb hF

omit hg [CompactSpace G] in
private theorem contraction (fields : Fields l P A g s n) (a : E4) :
    BoundedDerivatives l s n fun i x =>
      Lie.Ad G ((g i x)⁻¹) ((P i).curvature (A i) x ![x-c, a]) := by
  have hjk (j k : Fin 4) :
      BoundedDerivatives l s n fun i x =>
        (x-c) j • a k • Lie.Ad G ((g i x)⁻¹) (curvatureComponents (P i) (A i) j k x) := by
    have bc := fields (hn.mono fun _ hni => hni.curvatureComponents_sec j k) (hF j k)
    have bj : BoundedDerivatives l s n fun _ x => (x-c) j :=
      ((BoundedDerivatives.id hs hb).sub (.const hs c)).linear (Rn.proj j)
    exact bj.bilinear ((BoundedDerivatives.const hs (a k)).bilinear bc (.lsmul ℝ ℝ)) (.lsmul ℝ ℝ)
  refine (BoundedDerivatives.sum hs .univ fun j => BoundedDerivatives.sum hs .univ (hjk j)).congr ?_
  refine Eventually.of_forall fun i x _ => ?_
  rw [curvature_eq_sum]
  simp only [map_sum, map_smul]

variable (hsc : StarConvex ℝ c s)
include hsc

omit [CompactSpace G] in
/-- Fields (in particular, curvature) through order n give potentials
through order n via radial reconstruction. -/
private theorem pots_of_fields (fields : Fields l P A g s n) :
    GaugePotentials l P A g s n := by
  intro a
  refine BoundedDerivatives.of_euler hsc ?_ ((contraction (c := c) hs hn hb hF fields a).congr ?_)
  · filter_upwards [hn, hg] with _ hni hgi
    exact (hni.pot_smooth hgi.frame).clm_apply contDiffOn_const
  · filter_upwards [hn, hg] with i hni hgi x hx
    rw [hni.curvature_framed hgi.frame hx]
    exact Formula.radial (Lie.ad G)
      ((hni.pot_smooth hgi.frame).contDiffAt (hs.mem_nhds hx))
      ((hs.eventually_mem hx).mono fun _ hy => hgi.radial _ hy) a

private theorem fields_all : Fields l P A g s n := by
  induction n with
  | zero => exact fields_zero hs hn hg
  | succ n ih => exact fields_succ hs hn hg ih (pots_of_fields hs hn hg hb hF hsc ih)

end

private theorem uniform_of_all {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : I → E4 → W} (h : ∀ n, BoundedDerivatives l s n f) :
    UniformDerivatives l f s :=
  ⟨(h 0).smooth, fun n => (h n).bound le_rfl⟩

theorem uniform_pot (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (_hc : c ∈ s) (hs' : StarConvex ℝ c s)
    (hn : ∀ᶠ i in l, RegularConnection (P i) (A i) s)
    (hF : CurvatureBounds l P A s)
    (hg : ∀ᶠ i in l, IsRadial (P i) (A i) c (g i) s) :
    UniformDerivatives l (fun i => (P i).potential (g i) (A i)) s := by
  apply uniform_of_all
  intro n
  exact BoundedDerivatives.of_apply hs E4.basis.toBasis fun _ =>
    pots_of_fields hs hn hg hb hF hs' (fields_all hs hn hg hb hF hs') _

theorem uniform_field (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (_hc : c ∈ s) (hs' : StarConvex ℝ c s)
    (hn : ∀ᶠ i in l, RegularConnection (P i) (A i) s)
    (hF : CurvatureBounds l P A s)
    (hg : ∀ᶠ i in l, IsRadial (P i) (A i) c (g i) s)
    {ρ : G →G (V ≃L[ℝ] V)} {v : I → E4 → V}
    (hv : ∀ᶠ i in l, SmoothSection (P i) ρ (v i) s)
    (hJ : BoundedCovariantJets l P A ρ v s) :
    UniformDerivatives l (fun i x => ρ ((g i x)⁻¹) (v i x)) s :=
  uniform_of_all fun _ => fields_all hs hn hg hb hF hs' hv hJ

end Yamabe.Uhlenbeck.RadialGauge

end
end OAI
