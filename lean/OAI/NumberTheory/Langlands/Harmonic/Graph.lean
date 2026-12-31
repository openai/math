module

public import OAI.NumberTheory.Langlands.Harmonic.Kernel
public import OAI.NumberTheory.Langlands.HilbRepIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The kernel of a graph profile and its action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open CompactlySupported HeckeLFunctions Arena PTensor Schatten

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {Y : Type} [TopologicalSpace Y] (H : Harmonic K)
  (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) {P : Permission (TimeGroup K)}

open _root_.MeasureTheory TimeGroup

local notation "Test" => C_c(TimeGroup K, ℂ)

/-- Averaged pullback (ring:integral). -/
def average (b : Test) : H.unary →L[ℂ] H.unary :=
  pointInt (kappa K) fun z => b z • (H.unaryPull z).L

lemma integrable_average (b : Test) (x) :
    Integrable (fun z => b z • H.unaryPull z x) (kappa K) :=
  integrable_graph_weight b (H.continuous_unaryPull x)

lemma average_apply (b : Test) (x) :
    H.average b x = ∫ z, b z • H.unaryPull z x ∂kappa K :=
  pointInt_apply (T := fun z => b z • (H.unaryPull z).L) (H.integrable_average b) x

@[simp] lemma aug_average (b : Test) (x) :
    H.q.aug (H.average b x) = graphMu b * H.q.aug x := by
  rw [average_apply, ← H.q.aug.integral_comp_comm (H.integrable_average b x), graphMu_apply]
  simp [integral_mul_const]

@[simp] lemma top_average (b : Test) (x) :
    H.q.top (H.average b x) = graphNu b * H.q.top x := by
  rw [average_apply, ← H.q.top.integral_comp_comm (H.integrable_average b x), graphNu_apply]
  simp [← mul_assoc, integral_mul_const]

@[simp] lemma mid_average (b : Test) (x) :
    H.q.mid (H.average b x) = graphOp H b (H.q.mid x) := by
  rw [average_apply, ← H.q.mid.integral_comp_comm (H.integrable_average b x)]
  simp [graphOp_apply]

/-- Square kernel relation on a graph profile (permission-independent). -/
structure KernelGraph (b : Test) (x : H.R 2) : Prop where
  homog : (H.R 2).gr.Homog 2 x
  mu : H.oneCoord 0 x = graphMu b
  nu : H.oneCoord 1 x = graphNu b
  op : H.mixedAct (H.twoCoord PairIdx.two x) = graphOp H b

lemma kernel_graph_iff {U : Set (TimeGroup K)} (hu : IsOpen U)
    (b : CcOnC U) (x : H.R 2) :
    H.Kernel d ((Permission.pair U hu).graphC Y PairIdx.two b) x ↔
      H.KernelGraph b x := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · have h := hx.vertex (0 : Fin 2)
      rw [charge_graph] at h
      simpa [PairIdx.two,Permission.pair] using h
    · have h := hx.vertex (1 : Fin 2)
      rw [charge_graph] at h
      simpa [PairIdx.two,Permission.pair] using h
    · have h := hx.edge PairIdx.two
      rwa [Permission.edge_graph, ite_eq_left rfl] at h
  · intro hx; refine ⟨hx.1, ?_, ?_⟩
    · intro (i : Fin 2)
      fin_cases i
      · rw [charge_graph]
        simpa [PairIdx.two,Permission.pair] using hx.mu
      · rw [charge_graph]
        simpa [PairIdx.two,Permission.pair] using hx.nu
    · intro (p : PairIdx 2)
      rw [Subsingleton.elim p PairIdx.two]
      rw [Permission.edge_graph, ite_eq_left rfl]; exact hx.op

lemma exists_kernelGraph_iff (t : H.MixedTrace) (b : Test) :
    (∃ x, H.KernelGraph b x) ↔ IsTraceClass (graphOp H b) := by
  let f : CcOnC Set.univ := ⟨b, Set.subset_univ _⟩
  exact (exists_congr (fun x =>
    (H.kernel_graph_iff (Y := Unit) 0 isOpen_univ f x).symm)).trans
      (H.exists_kernel_graph_iff (Y := Unit) (P := Permission.pair _ isOpen_univ) 0 t PairIdx.two f)

variable [Nontrivial H]

lemma KernelGraph.unique {H : Harmonic K} [Nontrivial H] (t : H.MixedTrace)
    {b} {x y} (hx : H.KernelGraph b x) (hy : H.KernelGraph b y) : x = y :=
  let f : CcOnC Set.univ := ⟨b, Set.subset_univ _⟩
  let h := H.kernel_graph_iff (Y := Unit) 0 isOpen_univ f
  Kernel.unique t ((h _).mpr hx) ((h _).mpr hy)

lemma kernelGraph_iff (b : Test) (k) :
    H.KernelGraph b k ↔
      (H.R 2).gr.Homog 2 k ∧ H.squareAct k = H.average b := by
  constructor
  · intro h
    refine ⟨h.1, ContinuousLinearMap.ext fun x => H.q.ext ?_ ?_ ?_⟩
    · rw [(H.squareAct_coords h.1 x).1, aug_average, h.mu]
    · rw [(H.squareAct_coords h.1 x).2.2, mid_average, h.op]
    · rw [(H.squareAct_coords h.1 x).2.1, top_average, h.nu]
  · rintro ⟨h,he⟩
    refine ⟨h, ?_, ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · simpa [he] using (H.squareAct_coords h 1).1.symm
    · simpa [he] using (H.squareAct_coords h H.ornt).2.1.symm
    · simpa [he] using (H.squareAct_coords h (H.q.form v)).2.2.symm

lemma KernelGraph.action {H : Harmonic K} [Nontrivial H] {b k} (h : H.KernelGraph b k) :
    H.squareAct k = H.average b :=
  ((H.kernelGraph_iff b k).mp h).2

/-- Norm equivalence (kern:action). -/
lemma kernelGraph_norm (t : H.MixedTrace) :
    ∃ C > (0:ℝ), ∀ {b k}, H.KernelGraph b k →
      ‖k‖ ≤ C * (‖graphMu b‖ + ‖graphNu b‖ + traceNorm (graphOp H b)) ∧
      ‖graphMu b‖ + ‖graphNu b‖ + traceNorm (graphOp H b) ≤ C * ‖k‖ := by
  let C := 1 + ‖H.realizeR 2‖ + 3 * ‖H.observeR 2‖
  refine ⟨C, by unfold C; positivity, fun {b k} h => ?_⟩
  rw [← h.mu, ← h.nu, ← h.op, t.norm]
  let v := H.observeR 2 k
  let S := ‖v.1 0‖ + ‖v.1 1‖ + ‖v.2 PairIdx.two‖
  change ‖k‖ ≤ C * S ∧ S ≤ C * ‖k‖
  have ha := norm_nonneg (v.1 0); have hb := norm_nonneg (v.1 1)
  have hc := norm_nonneg (v.2 PairIdx.two)
  have hS : 0 ≤ S := add_nonneg (add_nonneg ha hb) hc
  have hl : ‖v‖ ≤ S := by
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hS, pi_norm_le_iff_of_nonneg hS]
    constructor
    · intro i; fin_cases i
      · change ‖v.1 0‖ ≤ S; dsimp only [S]; linarith
      · change ‖v.1 1‖ ≤ S
        dsimp only [S]; linarith
    · intro p; rw [Subsingleton.elim p PairIdx.two]; dsimp only [S]; linarith
  have hr : S ≤ 3 * ‖v‖ := by
    have hl₁ : ‖v.1‖ ≤ ‖v‖ := le_max_left ..
    have hl₂ : ‖v.2‖ ≤ ‖v‖ := le_max_right ..
    dsimp only [S]
    linarith [norm_le_pi_norm v.1 0, norm_le_pi_norm v.1 1, norm_le_pi_norm v.2 PairIdx.two]
  constructor
  · calc
      _ = ‖H.realizeR 2 v‖ := congrArg Norm.norm (H.realize_observe h.1).symm
      _ ≤ ‖H.realizeR 2‖ * ‖v‖ := (H.realizeR 2).le_opNorm v
      _ ≤ C * S := by
        gcongr
        dsimp only [C]; linarith [norm_nonneg (H.observeR 2)]
  · calc
      _ ≤ 3 * ‖v‖ := hr
      _ ≤ 3 * (‖H.observeR 2‖ * ‖k‖) :=
        mul_le_mul_of_nonneg_left ((H.observeR 2).le_opNorm k) (by norm_num)
      _ ≤ C * ‖k‖ := by
        rw [← mul_assoc]
        gcongr
        dsimp only [C]; linarith [norm_nonneg (H.realizeR 2)]

end OAI.NumberTheory.Langlands.Harmonic
