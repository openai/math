module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine
import OAI.NumberTheory.Langlands.URep.UDiffBasic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Infinitesimal rotations: elementary jet calculus

A jet here concerns continuous functions vanishing at the identity
and differentiable there in exponential coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


structure Jet (f : G → E) (L : LieAlg G →L[ℝ] E) : Prop where
  cont : Continuous f
  zero : f 1 = 0
  deriv : HasFDerivAt (fun x => f (LieAlg.exp x)) L 0

variable {f g : G → E} {L T : LieAlg G →L[ℝ] E}

lemma Jet.add (hf : Jet f L) (hg : Jet g T) : Jet (fun h => f h + g h) (L + T) :=
  ⟨hf.cont.add hg.cont,by rw [hf.zero,hg.zero,add_zero],hf.deriv.add hg.deriv⟩

lemma Jet.sub (hf : Jet f L) (hg : Jet g T) : Jet (fun h => f h - g h) (L - T) :=
  ⟨hf.cont.sub hg.cont,by rw [hf.zero,hg.zero,sub_zero],hf.deriv.sub hg.deriv⟩

lemma Jet.smul (hf : Jet f L) (a : ℝ) : Jet (fun h => a • f h) (a • L) :=
  ⟨continuous_const.smul hf.cont, by rw [hf.zero,smul_zero], hf.deriv.const_smul a⟩

lemma Jet.map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Jet f L) (A : E →L[ℝ] F) : Jet (fun h => A (f h)) (A.comp L) :=
  ⟨A.continuous.comp hf.cont, by rw [hf.zero,map_zero], A.hasFDerivAt.comp _ hf.deriv⟩

lemma jet_zero : Jet (fun _ : G => (0:E)) 0 :=
  ⟨continuous_const,rfl,hasFDerivAt_const ..⟩

lemma jet_sum {ι : Type} (s : Finset ι) {f : ι → G → E}
    {A : ι → LieAlg G →L[ℝ] E} (h : ∀ i, Jet (f i) (A i)) :
    Jet (fun g => ∑ i ∈ s, f i g) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact jet_zero
  | insert i _ ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

lemma jet_basis {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G))
    {r : ι → G → ℝ} (hr : ∀ i, Jet (r i) (innerSL ℝ (b i)))
    (A : LieAlg G →L[ℝ] E) :
    Jet (fun h => ∑ i, r i h • A (b i)) A := by
  let B i := ContinuousLinearMap.toSpanSingleton ℝ (A (b i))
  have e := jet_sum Finset.univ (fun i => (hr i).map (B i))
  have q : ∑ i, (B i).comp (innerSL ℝ (b i)) = A := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    change ∑ i, ⟪b i,x⟫ • A (b i) = _
    simp_rw [← map_smul]
    rw [← map_sum,b.sum_repr']
  rw [q] at e
  exact e


section

variable [IsMatrixLie G]

lemma Jet.local_estimate (hf : Jet f L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : LieAlg G), ‖f (LieAlg.exp x) - L x‖ ≤ ε * ‖x‖ := by
  simpa [hf.zero] using hf.deriv.isLittleO.def he

variable {u : G → LieAlg G}

private lemma jet_lower (hu : Jet u 1) :
    ∀ᶠ x in 𝓝 (0 : LieAlg G), ‖x‖ ≤ 2 * ‖u (LieAlg.exp x)‖ := by
  filter_upwards [hu.local_estimate (by norm_num : (0:ℝ) < 1/2)] with x h
  have h' : ‖u (LieAlg.exp x) - x‖ ≤ _ := h
  rw [norm_sub_rev] at h'
  linarith [norm_sub_norm_le x (u (LieAlg.exp x))]

lemma Jet.local_inj (hu : Jet u 1) : ∀ᶠ g in 𝓝 (1:G), u g = 0 → g = 1 := by
  rw [← LieAlg.map_nhds_exp, eventually_map]
  filter_upwards [jet_lower hu] with x h e
  rw [e,norm_zero,mul_zero,norm_le_zero_iff] at h
  rw [h, LieAlg.exp_zero]

lemma Jet.negligible (hu : Jet u 1) (hf : Jet f 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g in 𝓝 (1:G), ‖f g‖ ≤ ε * ‖u g‖ := by
  rw [← LieAlg.map_nhds_exp, eventually_map]
  filter_upwards [jet_lower hu, hf.local_estimate (half_pos he)] with x h e
  rw [zero_apply,sub_zero] at e
  exact e.trans ((mul_le_mul_of_nonneg_left h (half_pos he).le).trans_eq (by ring))

lemma Jet.pull {H : Type} [Group H] [TopologicalSpace H] [IsMatrixLie H]
    (hf : Jet f L) (q : H →ₜ* G)
    (A : LieAlg H →L[ℝ] E) (e : ∀ x, L (LieAlg.map q x) = A x) :
    Jet (fun h => f (q h)) A where
  cont := hf.cont.comp q.continuous
  zero := by rw [map_one,hf.zero]
  deriv := by
    let B := (LieAlg.map q).toLinearMap.toContinuousLinearMap
    have r : HasFDerivAt (fun x => f (LieAlg.exp x)) L (B 0) := by rw [map_zero]; exact hf.deriv
    simp only [← LieAlg.exp_map]
    rw [← show L.comp B = A from ContinuousLinearMap.ext e]
    exact r.comp _ B.hasFDerivAt

end

variable {S : UDual G → Prop} {c : Cut G} {X : UDual G}

def OnCut.lin (o : OnCut c X) : LieAlg c.H →L[ℝ] X.Mat :=
  o.diff.toLinearMap.toContinuousLinearMap

lemma OnCut.jet (o : OnCut c X) : Jet (fun h => o.ρ h - 1) o.lin where
  cont := o.continuous.sub continuous_const
  zero := by rw [map_one,sub_self]
  deriv := by
    have e x : o.ρ (LieAlg.exp x) = NormedSpace.exp (o.lin x) :=
      o.rep.ρ_exp x
    simp only [e]
    have h : HasFDerivAt NormedSpace.exp (1 : X.Mat →L[ℝ] X.Mat) (o.lin 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    exact (h.comp _ o.lin.hasFDerivAt).sub_const _

lemma OnCut.skew (o : OnCut c X) (x) : star (o.diff x) = -o.diff x :=
  o.rep.diff_skew x

lemma Cut.Detected.total (hc : c.Detected S) (x : LieAlg c.H)
    (h : ∀ X, S X → ∀ o : OnCut c X, o.diff x = 0) : x = 0 := by
  apply LieAlg.eq_of_exp_smul
  intro t
  rw [smul_zero,LieAlg.exp_zero]
  refine hc _ (fun X hv o => ?_)
  calc
    _ = NormedSpace.exp (o.diff (t • x)) := o.rep.ρ_exp _
    _ = 1 := by rw [map_smul,h X hv o,smul_zero,NormedSpace.exp_zero]

/-- Differententials span the dual. -/
lemma Cut.Detected.span (hc : c.Detected S) (W : Submodule ℝ (LieAlg c.H))
    (h : ∀ X, S X → ∀ (o : OnCut c X) (l : X.Mat →L[ℝ] ℝ) (x),
      l.comp o.lin = innerSL ℝ x → x ∈ W) : W = ⊤ := by
  have w : Wᗮ = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    change x = 0
    apply hc.total
    intro X hv o
    apply dual_ext
    intro l
    rw [map_zero]
    let L := l.toContinuousLinearMap.comp o.lin
    let y := (InnerProductSpace.toDual ..).symm L
    have e z : ⟪y,z⟫ = L z := InnerProductSpace.toDual_symm_apply
    have m : y ∈ W := h X hv o l.toContinuousLinearMap y
      (ContinuousLinearMap.ext fun z => (e z).symm)
    exact (e x).symm.trans (hx y m)
  rw [← W.orthogonal_orthogonal,w]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
