module

public import OAI.NumberTheory.Langlands.Harmonic.Graph
public import OAI.NumberTheory.Langlands.Harmonic.ModelE
public import OAI.NumberTheory.Langlands.TwistBy

/-!
# The kernel relation with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open CompactlySupported HeckeLFunctions Arena PTensor Schatten

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {Y : Type} [TopologicalSpace Y] (H : Harmonic K)
  (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) {P : Permission (TimeGroup K)}


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Coefficientwise kernel relation. -/
def KernelE (h : TwistBy E (P.DvsC Y)) (x : H.RE E P.n) : Prop :=
  ∀ l, H.Kernel d (h l) (leftSlice l x)

open CategoryTheory

lemma KernelPull.twist {H : Harmonic K} {d : C_c(Y, ℂ) →ₗ[ℂ] ℂ}
    {Q : Permission (TimeGroup K)} {s : P ⟶ Q}
    {φ : Q.DvsC Y →ₗ[ℂ] P.DvsC Y}
    (hp : H.KernelPull d s φ) (u : E →L[ℂ] F)
    {h x} (hx : H.KernelE d h x) :
    H.KernelE d (TwistBy.map u φ h) (H.pullRE s.sub u x) := by
  intro l
  rw [pullRE,leftSlice_map]
  exact hp (hx _)

namespace KernelE

variable {H d} [FiniteDimensional ℂ E] {h : TwistBy E (P.DvsC Y)}
  {x y : H.RE E P.n}

lemma homog (hx : H.KernelE d h x) :
    (H.grE E P.n).Homog 2 x :=
  CGrade.homog_twist_iff.mpr fun l => (hx l).homog

variable [Nontrivial H]

lemma unique (t : H.MixedTrace) (hx : H.KernelE d h x)
    (hy : H.KernelE d h y) : x = y :=
  leftSlice_ext fun l => Kernel.unique t (hx l) (hy l)

lemma invariant (t : H.MixedTrace) (hx : H.KernelE d h x)
    {Γ : Type} (s : Γ → (P ⟶ P))
    (φ : Γ → P.DvsC Y →ₗ[ℂ] P.DvsC Y)
    (ρ : Γ → E →L[ℂ] E)
    (hp : ∀ a, H.KernelPull d (s a) (φ a))
    (hi : ∀ a, TwistBy.map (ρ a) (φ a) h = h) :
    x ∈ H.invarPiece (fun a => (s a).sub) ρ 2 := by
  refine ⟨hx.homog, fun a => ?_⟩
  exact unique t ((hi a).symm ▸ (hp a).twist (ρ a) hx) hx

end KernelE

lemma exists_kernelE_iff [FiniteDimensional ℂ E]
    (t : H.MixedTrace) (h : TwistBy E (P.DvsC Y)) :
    (∃ x, H.KernelE d h x) ↔
      ∀ l p, IsTraceClass (graphOp H (P.edgeC Y p (h l))) := by
  refine ⟨fun ⟨_,hx⟩ l => (hx l).traceClass t, fun ht => ?_⟩
  let b := Module.finBasis ℂ E
  choose x hx using fun i => (H.exists_kernel_iff d t _).mpr (ht (coeff b i))
  refine ⟨∑ i, b i ⊗πₜ[ℂ] x i, fun l => ?_⟩
  have : h l = ∑ i, l (b i) • h (coeff b i) := by
    simp only [← map_smul, ← map_sum, sum_coeff]
  rw [this,map_sum]
  refine Kernel.sum fun i _ => ?_
  rw [leftSlice_tmul]
  exact (hx i).smul _

/-- Coefficientwise square kernel, permission-independent. -/
def KernelGraphE (b : TwistBy E C_c(TimeGroup K, ℂ)) (x : H.RE E 2) : Prop :=
  ∀ l, H.KernelGraph (b l) (leftSlice l x)

section
variable (Y)

/-- The square divisor profile with coefficients, assuming all components are supported
in a given permission. -/
def graphProfile {U : Set (TimeGroup K)} (hu : IsOpen U)
    (b : TwistBy E C_c(TimeGroup K, ℂ))
    (hb : ∀ l, tsupport (b l) ⊆ U) :
    TwistBy E ((Permission.pair U hu).DvsC Y) :=
  ((Permission.pair U hu).graphC Y PairIdx.two).comp (b.codRestrict _ hb)

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma graphProfile_apply {U : Set (TimeGroup K)} (hu : IsOpen U)
    (b : TwistBy E C_c(TimeGroup K, ℂ))
    (hb : ∀ l, tsupport (b l) ⊆ U) (l) :
    graphProfile Y hu b hb l =
      (Permission.pair U hu).graphC Y PairIdx.two ⟨b l,hb l⟩ := rfl

end

lemma kernelE_graph_iff {U : Set (TimeGroup K)} (hu : IsOpen U)
    (b : TwistBy E C_c(TimeGroup K, ℂ))
    (hb : ∀ l, tsupport (b l) ⊆ U) (x : H.RE E 2) :
    H.KernelE d (graphProfile Y hu b hb) x ↔ H.KernelGraphE b x :=
  forall_congr' fun l => H.kernel_graph_iff d hu ⟨b l,hb l⟩ _

variable [FiniteDimensional ℂ E]

lemma exists_kernelGraphE_iff (t : H.MixedTrace) (b : TwistBy E C_c(TimeGroup K, ℂ)) :
    (∃ x, H.KernelGraphE b x) ↔ ∀ l, IsTraceClass (graphOp H (b l)) := by
  refine ⟨fun ⟨x,hx⟩ l => (H.exists_kernelGraph_iff t _).mp ⟨_,hx l⟩, fun ht => ?_⟩
  have hb := fun l => Set.subset_univ (tsupport (b l))
  let P := Permission.pair (Set.univ : Set (TimeGroup K)) isOpen_univ
  have hp (l) (p : PairIdx 2) :
      IsTraceClass (graphOp H (P.edgeC Unit p (graphProfile Unit isOpen_univ b hb l))) := by
    rw [Subsingleton.elim p PairIdx.two, graphProfile_apply, Permission.edge_graph, ite_eq_left rfl]
    exact ht l
  obtain ⟨x,hx⟩ := (H.exists_kernelE_iff (Y := Unit) 0 t (graphProfile Unit isOpen_univ b hb)).mpr hp
  exact ⟨x,(H.kernelE_graph_iff (Y := Unit) 0 isOpen_univ b hb x).mp hx⟩

namespace KernelGraphE

variable {H} {b : TwistBy E C_c(TimeGroup K, ℂ)} {x y : H.RE E 2}

lemma homog (hx : H.KernelGraphE b x) : (H.grE E 2).Homog 2 x :=
  CGrade.homog_twist_iff.mpr fun l => (hx l).homog

lemma unique [Nontrivial H] (t : H.MixedTrace) (hx : H.KernelGraphE b x)
    (hy : H.KernelGraphE b y) : x = y :=
  leftSlice_ext fun l => KernelGraph.unique t (hx l) (hy l)

end KernelGraphE
end OAI.NumberTheory.Langlands.Harmonic
