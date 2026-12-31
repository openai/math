module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Cloud
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rigidity and rotation of stamped bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

open scoped RealInnerProductSpace

abbrev Block (d : ℕ) := Fin d → V d

variable {d : ℕ} {v w : Block d}

private theorem basis_exists (hv : LinearIndependent ℝ v) :
    ∃ b : Module.Basis (Fin d) ℝ (V d), ⇑b = v :=
  ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' _ hv (by simp [V])⟩

theorem rotate (h : stamp v = stamp w) (hw : LinearIndependent ℝ w) :
    ∃ g : OrthoGroup d, g ∘ v = w := by
  obtain ⟨b, rfl⟩ := basis_exists ((independent_stamp h).mpr hw)
  obtain ⟨c, rfl⟩ := basis_exists hw
  let f := b.equiv c (.refl _)
  have hf (i) : f (b i) = c i := b.equiv_apply ..
  refine ⟨f.isometryOfInner ?_, funext hf⟩
  intro x y
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, hf, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_stamp h]

theorem block_ext (hv : LinearIndependent ℝ v) {x y : V d}
    (h : ∀ i, ⟪x, v i⟫ = ⟪y, v i⟫) : x = y := by
  obtain ⟨b, rfl⟩ := basis_exists hv
  refine ext_inner_right ℝ fun z => ?_
  rw [← b.sum_repr z]
  simp only [inner_sum, real_inner_smul_right, h]

theorem block_iso_ext (hv : LinearIndependent ℝ v) {g f : OrthoGroup d}
    (h : ∀ i, g (v i) = f (v i)) : g = f := by
  obtain ⟨b, rfl⟩ := basis_exists hv
  apply LinearIsometryEquiv.ext
  intro x
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, h]

/-- Stamp and restriction to a full block determine remaining vectors. -/
theorem block_determines {I : Type} [Fintype I] {x y : I → V d} (h : stamp x = stamp y)
    (hv : LinearIndependent ℝ v) (e : Fin d → I)
    (hx : x ∘ e = v) (hy : y ∘ e = v) :
    x = y := by
  funext i
  refine block_ext hv fun j => ?_
  have := inner_stamp h i (e j)
  change ⟪_, (x ∘ e) j⟫ = ⟪_, (y ∘ e) j⟫ at this
  rwa [hx, hy] at this

/-! We work via the compact projection in continuous linear maps;
no topology/measurable instances for isometries needed. -/

def proj (g : OrthoGroup d) : V d →L[ℝ] V d :=
  g.toContinuousLinearEquiv.toContinuousLinearMap

theorem mem_proj (f : V d →L[ℝ] V d) :
    f ∈ range proj ↔ ∀ x, ‖f x‖ = ‖x‖ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.norm_map
  · intro h
    let g : V d →ₗᵢ[ℝ] V d := ⟨f.toLinearMap, h⟩
    exact ⟨LinearIsometryEquiv.ofSurjective g
      (g.toLinearMap.surjective_of_injective g.injective), rfl⟩

theorem compact_proj : IsCompact (range (proj (d := d))) := by
  have hc : IsClosed (range (proj (d := d))) := by
    rw [show range proj = {f : V d →L[ℝ] V d | ∀ x, ‖f x‖ = ‖x‖} from Set.ext mem_proj,
      ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall 0 1).of_isClosed_subset hc (fun f hf => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact f.opNorm_le_bound zero_le_one fun x => by rw [one_mul, (mem_proj f).mp hf x]

theorem measurable_proj_inv {W : Type} [MeasurableSpace W] {g : W → OrthoGroup d}
    (hg : Measurable (proj ∘ g)) :
    Measurable (fun w => proj (g w)⁻¹) := by
  have : (fun w => proj (g w)⁻¹) =
      ContinuousLinearMap.adjoint ∘ (proj ∘ g) :=
    funext fun w => (g w).adjoint_eq_symm.symm
  rw [this]
  exact ContinuousLinearMap.adjoint.continuous.measurable.comp hg

/-- Measurable selection on compact sets, supplied separately. -/
def Selector : Prop :=
  ∀ {X Y : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {K : Set X}, IsCompact K → K.Nonempty →
    ∀ {f : X → Y}, Continuous f →
      ∃ s : Y → X, Measurable s ∧ (∀ y, s y ∈ K) ∧ ∀ y ∈ f '' K, f (s y) = y

abbrev Table (I : Type) := (I → ℤ) → ℝ

theorem orient (sel : Selector)
    {K : Set (Block d)} (hc : IsCompact K) (hne : K.Nonempty)
    {W : Type} [MeasurableSpace W] {a b : W → Block d} {t : W → Table (Pair d)}
    (ha : Measurable a) (hb : Measurable b) (ht : Measurable t) :
    ∃ g : W → OrthoGroup d, Measurable (proj ∘ g) ∧
      ∀ w, a w ∈ K → b w ∈ K →
        (∃ r : OrthoGroup d, stamp (Sum.elim (r ∘ a w) (b w)) = t w) →
        stamp (Sum.elim (g w ∘ a w) (b w)) = t w := by
  let F (x : (V d →L[ℝ] V d) × Block d × Block d) :=
    (stamp (Sum.elim (x.1 ∘ x.2.1) x.2.2), x.2)
  have hF : Continuous F := by
    refine Continuous.prodMk (continuous_stamp.comp (continuous_pi ?_)) continuous_snd
    rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;> fun_prop
  obtain ⟨s, hsm, hs, hr⟩ := sel (compact_proj.prod (hc.prod hc))
    ((range_nonempty _).prod (hne.prod hne)) hF
  let y (w) := (t w, a w, b w)
  choose g hg using fun w => (hs (y w)).1
  refine ⟨g, ?_, ?_⟩
  · rw [show proj ∘ g = fun w => (s (y w)).1 from funext hg]
    exact (hsm.comp (ht.prodMk (ha.prodMk hb))).fst
  · rintro w haw hbw ⟨r, he⟩
    have e := hr (y w) ⟨(proj r, a w, b w), ⟨mem_range_self _, haw, hbw⟩,
      Prod.ext he rfl⟩
    have h := congrArg Prod.snd e
    have e' := congrArg Prod.fst e
    simp only [F] at h e'
    rw [← hg, h] at e'
    exact e'

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
