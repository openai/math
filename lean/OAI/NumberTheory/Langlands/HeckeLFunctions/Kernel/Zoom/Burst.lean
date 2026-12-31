module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Count
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Rate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Copies
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.SchattenFinite
import OAI.NumberTheory.Langlands.Schatten.Block
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.TimeGroup.Test

/-!
# Sharp cutoff via census and Laplacian

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open LieTheory.Langlands

/-! ## Sharp spectral bound via the census and a single-mode bound -/

section

open _root_.Filter _root_.Topology Schatten TimeGroup Nuc
open scoped ENNReal NNReal ContDiff

section Burst
variable (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]

/-- Operator norm on a single unitary type. -/
def Burst : Prop :=
  ∀ (p : ℝ → TimeGroup G → ℂ), Zooming p →
    ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ ε in 𝓝[>] 0, ∀ m : TimeMode G,
        (ε^2 * height m)^N * ‖copy (p ε) m‖ ≤ A * ε^(dim G + 1)
end Burst

section Transfer
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
variable (q : LieQuotient K)

/-- Only level invariants contribute to the copy sum. -/
def Transfer : Prop :=
  ∀ (f : TimeGroup q.G → ℂ), IsGroupTest f →
    (∀ m, m ∉ Set.range (pull q) → copy (lift q f) m = 0) ∧
      ∀ m : TimeMode q.G, traceNorm (copy (lift q f) (pull q m)) ≤ m.1.dim * ‖copy f m‖

end Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {V : HilbRep (TimeGroup K)} (d : V.TimeDecomp)
    (q : LieQuotient K)

lemma tc_le (r : Transfer q)
    (f : TimeGroup q.G → ℂ) (hf : IsGroupTest f) :
    eTraceNorm (V.timeAverage (lift q f)) ≤
      ∑' m, ENNReal.ofReal (‖copy f m‖ * size d q m) := by
  have t := test q hf
  have g : Test (lift q f) := ⟨t.continuous,t.hasCompactSupport⟩
  have b : Blocks d.emb d.emb (V.timeAverage (lift q f)) (fun i => copy (lift q f) i.1) :=
    ⟨d.sum, d.sum.1, fun i x => (emb_copy d g i x).symm⟩
  rw [b.eTraceNorm_eq, ENNReal.tsum_sigma (fun (m : TimeMode K) (_ : Fin (d.mult m)) =>
    eTraceNorm (copy (lift q f) m))]
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨v,l⟩ := r f hf
  rw [← (pull_injective q).tsum_eq]
  · refine ENNReal.tsum_le_tsum fun m => ?_
    rw [← (isTraceClass_of_finite_dom _).ofReal_traceNorm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_left (l m) (by positivity)) ?_
    unfold size
    exact le_of_eq (by ring)
  · intro m hm
    by_contra h
    simp [v m h] at hm

set_option backward.isDefEq.respectTransparency.types false in
lemma flash (r : Transfer q) (c : Census d q) (b : Burst q.G)
    (p : ℝ → TimeGroup q.G → ℂ)
    (t : ∀ ε, IsGroupTest (p ε)) (z : Zooming p) :
    Small (fun ε => eTraceNorm (V.timeAverage (lift q (p ε)))) := by
  obtain ⟨A,hA,a⟩ := b p z 0
  simp only [pow_zero,one_mul] at a
  obtain ⟨B,hB,b⟩ := b p z (dim q.G + 1)
  obtain ⟨C,hC,k⟩ := Count.scaled c
  have ap : 0 ≤ max A B := hA.trans (le_max_left ..)
  refine ⟨⟨C * max A B,mul_nonneg hC ap⟩, ?_⟩
  filter_upwards [a,b,Ioc_mem_nhdsGT (show 0 < (1/2 : ℝ) by norm_num)] with ε a b ⟨e,u⟩
  apply (tc_le d q r _ (t ε)).trans
  have w m : 0 ≤ size d q m := by unfold size; positivity
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (norm_nonneg _) (w m)),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine k ε _ _ e u ap (fun m => mul_nonneg (norm_nonneg _) (w m)) ?_ ?_ s
  · intro m
    refine mul_le_mul_of_nonneg_right ((a m).trans ?_) (w m)
    gcongr; exact le_max_left ..
  · intro m
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((b m).trans ?_) (w m)
    gcongr; exact le_max_right ..

theorem sharp (H : Harmonic K) (d : H.toHilbRep.TimeDecomp)
    (c : ∀ q, Census d q) (r : ∀ q : LieQuotient K, Transfer q) (b : ∀ q : LieQuotient K, Burst q.G) :
    Sharp H := by
  intro q f t z a θ h
  have s : IsGroupTest (normalize f) := by
    have e : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (x/2)) := by fun_prop
    exact ⟨(IsC.postcomp smooth_time e).smul t.smooth, compact_normalize t.hasCompactSupport⟩
  have w := flash d q (r q) (c q) (b q) (bit θ (normalize f)) (bit_test h s)
    (h.zooming s.smooth (by rwa [normalize_one]))
  have eq ε : normalize (lift q (bit θ f ε)) = lift q (bit θ (normalize f) ε) :=
    funext fun _ => smul_comm _ _ _
  simp_rw [Price.rt, eq]
  exact w

end

/-! ## Single type decay by Laplacian acceleration -/

section

open _root_.Filter _root_.Topology _root_.MeasureTheory TimeGroup Nuc

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

omit [IsCompactLie G] in
private lemma zoom_sum {ι : Type} [Fintype ι] {p : ι → ℝ → TimeGroup G → ℂ}
    (h : ∀ i, Zooming (p i)) : Zooming (fun ε => ∑ i, p i ε) where
  smooth ε := by
    intro g
    simp_rw [Finset.sum_apply]
    exact ContDiff.sum (fun i _ => (h i).smooth ε g)
  supp ε he := by
    intro g hg
    by_contra n
    apply hg
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => not_not.mp (fun hz => n ((h i).supp ε he hz)))
  zero := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => (h i).zero)
  scaled X := by
    unfold rescale
    simp_rw [Finset.sum_apply]
    exact ContDiffAt.sum (fun i _ => (h i).scaled X)

def spin {ι : Type} [Fintype ι] (v : ι → LieAlg (TimeGroup G))
    (f : TimeGroup G → ℂ) :=
  ∑ i, leftDeriv (v i) (leftDeriv (v i) f)

lemma Zooming.spin {p : ℝ → TimeGroup G → ℂ}
    (h : Zooming p) {ι : Type} [Fintype ι] (v : ι → LieAlg (TimeGroup G)) :
    Zooming (fun ε => ε^2 • Zoom.spin v (p ε)) := by
  convert zoom_sum (fun i => (h.der (v i)).der (v i)) using 1
  funext ε
  rw [Zoom.spin,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [step, sq, mul_smul]
  congr 1
  generalize leftDeriv (v i) (p ε) = f
  funext z
  change ε • _ = fderiv ℝ (ε • fun X => f (z * LieAlg.exp X)) 0 (v i)
  rw [fderiv_const_smul_field]
  rfl

variable [MeasurableSpace G] [BorelSpace G]

variable (G) in
def BallRate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] 0, (kappa G).real (ball (TimeGroup G) ε) ≤ C * ε ^ dim G

variable (G) in
def SpinLaw : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → LieAlg (TimeGroup G)),
    ∀ f, IsGroupTest f → ∀ m, copy (spin v f) m = -(height m • copy f m)

lemma copy_smul (f : TimeGroup G → ℂ) (a : ℝ) (m) :
    copy (a • f) m = a • copy f m := by
  unfold copy transform
  rw [← integral_smul]
  simp only [Pi.smul_apply, smul_assoc]

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
lemma height_nonneg (m : TimeMode G) : 0 ≤ height m :=
  add_nonneg (sq_nonneg _) m.1.casimir_nonneg

theorem burst (b : BallRate G) (s : SpinLaw G) : Burst G := by
  obtain ⟨ι,fin,v,hv⟩ := s
  intro p h N
  induction N generalizing p with
  | zero =>
    obtain ⟨C,c,u⟩ := b
    obtain ⟨A,a,w⟩ := h.bound
    refine ⟨A*C,mul_nonneg a c, ?_⟩
    filter_upwards [u,w,self_mem_nhdsWithin] with ε u w (e : 0 < ε)
    intro m
    rw [pow_zero,one_mul,copy,transform,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball _ ε)]
    · grw [norm_setIntegral_le_of_norm_le_const (ball_compact ε).measure_lt_top
        (C := A * ε) _]
      · grw [u]
        exact le_of_eq (by ring)
      intro z _
      grw [norm_smul, norm_xi_le,mul_one,w]
    · intro z hz
      have : p ε z = 0 := not_not.mp fun h' => hz (h.supp ε e h')
      rw [this]
      exact zero_smul ℂ (xi m.1 _ _)
  | succ N ih =>
    obtain ⟨A,a,w⟩ := ih _ (h.spin v)
    refine ⟨A,a, ?_⟩
    filter_upwards [w,self_mem_nhdsWithin] with ε w (e : 0 < ε)
    have t : IsGroupTest (p ε) :=
      ⟨h.smooth ε, .of_support_subset_isCompact (ball_compact ε) (h.supp ε e)⟩
    intro m
    specialize w m
    rw [copy_smul,hv _ t,norm_smul,norm_neg,norm_smul,
      Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (height_nonneg _)] at w
    rwa [pow_succ,mul_assoc,mul_assoc]

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
