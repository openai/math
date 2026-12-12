module

public import OAI.Yamabe.LowerBound.SurgeryCharts
import OAI.Yamabe.LowerBound.Transfer
import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.Manifolds.Smooth.Operations

/-!
Extending a collapsing cometric across a surgery tube by blending the old family with a
descending model in the tube chart.
-/

namespace OAI

noncomputable section

open Filter Set Topology

namespace Yamabe.LowerBound

open MetricCollapse Manifolds
open scoped Yamabe.NormedInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SurgeryExtension

/-! ### Blending two initially positive families with active collapse -/

private def CollapsingAt (V : Submodule ℝ E) (s : FamilyField E) (x : E) : Prop :=
  LocalDecomposition V s x True ∧ InitiallyPositive (s x)

private lemma CollapsingAt.congr {V : Submodule ℝ E} {s t : FamilyField E} {x : E}
    (hs : CollapsingAt V s x) (he : t =ᶠ[𝓝 x] s) :
    CollapsingAt V t x :=
  ⟨hs.1.congr he, he.eq_of_nhds.symm ▸ hs.2⟩

private lemma CollapsingAt.blend {V : Submodule ℝ E} {s t : FamilyField E} {x : E} {χ : E → ℝ}
    (hs : CollapsingAt V s x) (ht : CollapsingAt V t x)
    (hχ : SmoothAt ⊤ χ x ∧ ConstantAlong V χ x) (hr : ∀ᶠ y in 𝓝 x, χ y ∈ Icc 0 1) :
    CollapsingAt V (s.rescale (fun y => 1 - χ y) + t.rescale χ) x := by
  have ht₁ := ht.1.rescale hχ.1 hχ.2 (hr.mono fun _ h => h.1)
  have hs₁ := hs.1.rescale (smoothAt_const.sub hχ.1) (hχ.2.postcomp (1 - ·))
    (hr.mono fun _ h => sub_nonneg.mpr h.2)
  by_cases h : 0 < χ x
  · exact ⟨(hs₁.add ht₁).mono (fun _ => Or.inr ⟨trivial, h⟩), (ht.2.rescale ht.1 h).localDecomposition_add hs₁⟩
  · have h' : 0 < 1 - χ x := sub_pos.mpr ((not_lt.mp h).trans_lt zero_lt_one)
    exact ⟨(hs₁.add ht₁).mono (fun _ => Or.inl ⟨trivial, h'⟩), (hs.2.rescale hs.1 h').add_localDecomposition ht₁⟩

-- Keep uniform venue context in private lemmas.

venues X A
venues Y B

variable {s : FamilyField X} {j : Y → X} {z : Set Y} {f : E → Y} {o : Set E}
  (h : SurgeryExtension s j z f o)

/-! ### The model -/

/-- Constant shape collapsing in the distinguished direction. -/
private def modelFamily : CometricFamily E :=
  CometricFamily.backgroundTerm h.gram.inverse 0 + CometricFamily.exponentialTerm h.d 1 1

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma collapsingAt_modelFamily (x : E) : CollapsingAt h.V (fun _ => h.modelFamily) x := by
  have hq := h.isGram.pos_inverse
  have b : LocalDecomposition h.V (fun _ => CometricFamily.backgroundTerm h.gram.inverse 0) x False :=
    .backgroundTerm smoothAt_const smoothAt_const .const .const (.of_forall fun _ => hq.positiveSemidefinite)
      (.of_forall fun _ => le_rfl)
  have d : LocalDecomposition h.V (fun _ => CometricFamily.exponentialTerm h.d 1 1) x True :=
    .exponentialTerm h.d_mem smoothAt_const smoothAt_const .const .const zero_lt_one
      (.of_forall fun _ => zero_le_one) (fun _ => ⟨h.d_ne, zero_lt_one⟩)
  refine ⟨(b.add d).mono Or.inr, ?_⟩
  simpa [InitiallyPositive, modelFamily, CometricFamily.backgroundTerm, CometricFamily.exponentialTerm] using hq

/-! ### Building the shape on Y -/

private def blendedFamily (x : E) : CometricFamily B :=
  (s.pull j (f x)).rescale (1 - h.χ x) + (h.modelFamily.rescale (h.χ x)).push (diff f x)

omit [FiniteDimensional ℝ A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ B] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Well-definedness: deck changes of coordinates are affine isometries
fixing the preferred direction, hence preserve the model. -/
private lemma blendedFamily_eq_of_chart_eq {x y : E} (hx : x ∈ o) (hy : y ∈ o) (he : f x = f y) :
    h.blendedFamily x = h.blendedFamily y := by
  obtain ⟨eχ, L, ed, iso, ev⟩ := h.deck x hx y hy he
  have df : diff f x = diff f y ∘L L := by
    let g (w : E) := y + L (w - x)
    have ee : f =ᶠ[𝓝 x] f ∘ g := ev
    have dg : diff g x = L := by
      rw [diff_selfModel]
      exact ((L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add y).fderiv
    have e : g x = y := by simp [g]
    have s₁ : SmoothAt 1 f (g x) := by rw [e]; exact (h.localDiffeomorphismAt_chart y hy).smoothAt.of_le le_top
    have s₂ : SmoothAt 1 g x := smoothAt_const.add (smoothAt_const.clm_apply (smoothAt_id.sub smoothAt_const))
    rw [diff_congr ee, diff_comp s₁ s₂, dg, e]
  have iL : IsGramIso h.gram h.gram L := by
    refine ⟨?_, iso⟩
    have e : (diff f y).inverse ∘L diff f x = L := by
      ext; rw [df]; simp [isInvertible_differential (h.localDiffeomorphismAt_chart y hy)]
    rw [← e]
    exact (isInvertible_differential (h.localDiffeomorphismAt_chart y hy)).inverse.comp (isInvertible_differential (h.localDiffeomorphismAt_chart x hx))
  have ep : h.modelFamily.push L = h.modelFamily := by
    rw [modelFamily, CometricFamily.push_add, CometricFamily.push_exponentialTerm, CometricFamily.push_backgroundTerm,
      iL.push_inverse h.isGram, ed]
  rw [blendedFamily, blendedFamily, he, eχ, df, ← CometricFamily.push_push, CometricFamily.push_rescale _ _ L, ep]

omit [FiniteDimensional ℝ A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ B] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Consequently we obtain a global recipe, unchanged off the chart. -/
private lemma exists_extension :
    ∃ t : FamilyField Y,
      (∀ x ∈ o, t (f x) = h.blendedFamily x) ∧ EqOn t (s.pull j) (f '' o)ᶜ := by
  have (y : Y) : ∃ q, (∀ x ∈ o, f x = y → q = h.blendedFamily x) ∧
      (y ∉ f '' o → q = s.pull j y) := by
    by_cases hy : y ∈ f '' o
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨_, fun w hw e => h.blendedFamily_eq_of_chart_eq hx hw e.symm, fun hn => (hn ⟨x, hx, rfl⟩).elim⟩
    · exact ⟨_, fun w hw e => (hy ⟨w, hw, e⟩).elim, fun _ => rfl⟩
  choose t ht using this
  exact ⟨t, fun x hx => (ht _).1 x hx rfl, fun y => (ht y).2⟩

/-! ### In the unrolled chart

Off z the resulting cometric family is a blend of two good shapes. Near z the old
shape, even if singular before fading, drops out.
-/

omit [FiniteDimensional ℝ A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private lemma rescale_zero (hs : RegularFamily s) (x : X) :
    (s x).rescale 0 = 0 := by
  obtain ⟨G, _, _, _, g, w, V, rfl, la, tame⟩ := (hs x).2
  rw [← s.push_pull la, ← CometricFamily.push_rescale, tame.rescale_zero, CometricFamily.push_zero]

omit [FiniteDimensional ℝ B] in
omit [FiniteDimensional ℝ A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma collapsingAt_chart (hs : RegularFamily s)
    {t : FamilyField Y} (ht : ∀ x ∈ o, t (f x) = h.blendedFamily x)
    (x : E) (hx : x ∈ o) :
    CollapsingAt h.V (t.pull f) x := by
  let old := (s.pull j).pull f
  have eqn (w : E) (hw : w ∈ o) :
      t.pull f w = (old w).rescale (1 - h.χ w) + h.modelFamily.rescale (h.χ w) := by
    rw [FamilyField.pull_apply, ht w hw, blendedFamily, CometricFamily.pull_add,
      CometricFamily.pull_push _ (isInvertible_differential (h.localDiffeomorphismAt_chart w hw))]
    rfl
  have n := h.open_o.eventually_mem hx
  by_cases hz : f x ∈ z
  · apply (h.collapsingAt_modelFamily x).congr
    filter_upwards [n, h.cutoff_one_near_core x hx hz] with w hw hχ
    have hoff : (old w).rescale 0 = 0 := by
      change (((s _).rescale 0).pull (diff j (f w))).pull _ = 0
      rw [rescale_zero hs, CometricFamily.pull_zero, CometricFamily.pull_zero]
    rw [eqn w hw, hχ, CometricFamily.one_rescale, sub_self, hoff, zero_add]
  · have g : CollapsingAt h.V old x := by
      have a := h.localDiffeomorphismAt_chart x hx
      have b := h.localDiffeomorphismAt_off_core _ hz
      refine ⟨(h.collapse_on_overlap x hx hz).congr (s.pull_comp_eventually b a).symm, ?_⟩
      rw [FamilyField.initiallyPositive_pull_iff a, FamilyField.initiallyPositive_pull_iff b]
      exact (hs _).1
    exact (g.blend (h.collapsingAt_modelFamily x) (h.regular_cutoff x hx) (n.mono h.cutoff_mem_Icc)).congr (n.mono eqn)

/-! ### Transferring the bound -/

variable [CompactSpace X] [CompactSpace Y]

/-- Plugging preserves the low scalar-curvature cost. -/
public theorem exists_family_with_cost_bound (h : SurgeryExtension s j z f o) (hs : HasCostBound s) :
    ∃ sy, HasCostBound sy ∧ ∀ y ∉ f '' o, sy =ᶠ[𝓝 y] s.pull j := by
  obtain ⟨t, ht, ht'⟩ := h.exists_extension
  -- An open set where t is just transported by j;
  -- this open set and the chart together cover Y.
  let u := zᶜ ∩ (closure (f '' (o ∩ Function.support h.χ)))ᶜ
  have op : IsOpen u := h.closed.isOpen_compl.inter isClosed_closure.isOpen_compl
  have cover : (f '' o)ᶜ ⊆ u :=
    subset_inter (compl_subset_compl.mpr h.cover) (compl_subset_compl.mpr h.cutoff_support_subset)
  have eqn : EqOn t (s.pull j) u := by
    intro y hy
    by_cases m : y ∈ f '' o
    · obtain ⟨x, hx, rfl⟩ := m
      have off : h.χ x = 0 := by
        by_contra ne
        exact hy.2 (subset_closure ⟨x, ⟨hx, ne⟩, rfl⟩)
      rw [ht x hx, blendedFamily, off, sub_zero, CometricFamily.one_rescale,
        (h.collapsingAt_modelFamily x).1.rescale_zero, CometricFamily.push_zero, add_zero]
    · exact ht' m
  refine ⟨t, ?_, fun y hy => eqn.eventuallyEq_of_mem (op.mem_nhds (cover hy))⟩
  refine hs.transfer j u op (fun y hy => h.localDiffeomorphismAt_off_core y hy.1)
    (h.injOn_compl.mono inter_subset_left) eqn fun y hy => ?_
  have m : y ∈ f '' o := by_contra fun hn => hy (cover hn)
  obtain ⟨x, hx, rfl⟩ := m
  have g := h.collapsingAt_chart hs.regular ht x hx
  exact ⟨(FamilyField.initiallyPositive_pull_iff (h.localDiffeomorphismAt_chart x hx)).mp g.2,
    E, inferInstance, inferInstance, inferInstance, f, x, h.V, rfl, h.localDiffeomorphismAt_chart x hx, g.1⟩

end SurgeryExtension
end Yamabe.LowerBound

end

end OAI
