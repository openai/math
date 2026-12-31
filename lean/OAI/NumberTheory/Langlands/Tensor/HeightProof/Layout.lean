module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Window
public import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI

/-! From coarse estimates to a layout on finite labels.
Via spectral extension we can work with actual placements
on a complete CAT(0) spectral space. -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X K : Type} [Field K] {R : Comparisons K}

abbrev Window.Spec (W : Window R) : Type := spectrum W.B K W.w

/-- Movement budget: in the window, A; outside, w. -/
def Window.move (W : Window R) (A : ℝ) (p : W.Spec) : ℝ :=
  if p ∈ W.U then A else W.w

/-- Larger finite labels and a list of placements.
Two bounds:
* Modular prices over the window and with controlled gaps:
  placed prices of t high on average.
* Every boundary price has an extension with controlled gaps
  and placed prices low for given tests. -/
structure Layout (H : Price X K) (t : Test X K) (tests : Finset (Test X K))
    (W : Window R) (A Z : ℝ) (J : ℕ) where
  I : Type
  [finite : Fintype I]
  [inh : Nonempty I]
  Y : Type
  [finiteY : Fintype Y]
  [inhY : Nonempty Y]
  j : W.B → Y
  π : Y → W.B
  f : I → X → Y
  lower (q : Price Y K) : q.Law .trivial → q.Respects R → W.Has (q.along j) →
    (∀ y, q.gap .trivial y (j (π y)) ≤ Z) →
    value H t - 1 ≤ 𝔼 i, J * value (q.along (f i)) t
  upper (p : W.Spec) : ∃ q : Price Y K, q.Law .trivial ∧ q.along j = p.1 ∧
    (∀ y, q.gap .trivial y (j (π y)) ≤ W.move A p) ∧
    ∀ i T, T ∈ tests → J * value (q.along (f i)) T ≤ value H T + Real.log 2

attribute [instance] Layout.finite Layout.inh Layout.finiteY Layout.inhY

variable {H : Price X K} {A Z : ℝ} [CurvatureAPI]

theorem isCAT [MetricSpace X] (law : H.MetricLaw .trivial)
    (seg : HasSegments X) : CAT0 X where
  comparison x y t ht ht' := by
    have h := sub_nonneg.mpr ht'
    obtain ⟨z,hx,hy⟩ := seg x y h ht (sub_add_cancel ..)
    refine ⟨z,?_⟩
    intro w
    rw [mul_comm t (1-t)]
    simp_rw [← law.gap_eq] at hx hy ⊢
    exact law.gap_sq rfl h ht (sub_add_cancel ..) hx hy w

variable [ExtensionAPI] [ModularExtensionAPI]

/-- To draw a layout, start with placements u i : X → X
with two properties in complete CAT(0) spectral spaces:
a lower bound for placements via any map near the boundary
copy; an upper bound for placements via some map near
on the relevant points. Use one new label per point of X
on which placements rely; this ensures the lower hypothesis
can be used with a single map. -/
private theorem draw [Nonempty X] (rules : R.Rules) (sim : R.Simulation)
    (hh : H.Law .trivial)
    {t : Test X K} {tests : Finset (Test X K)}
    {D C} (feet : ∀ T ∈ tests, Foot T D C)
    {W : Window R} (b : X → W.B) (ha : 0 ≤ A)
    {J : ℕ} {I : Type} [Fintype I] [Nonempty I] (u : I → X → X)
    (low : ∀ {M : Type} [MetricSpace M] [CAT0 M] [Nonempty M] [CompleteSpace M]
      {p : Price M K}, p.MetricLaw .trivial → p.Respects R →
      ∀ e, W.Has (p.along e) → ∀ g, (∀ x, dist (g x) (e (b x)) ≤ Z) →
      value H t - 1 ≤ 𝔼 i, J * value (p.along (g ∘ u i)) t)
    (high : ∀ {M : Type} [MetricSpace M] [CAT0 M] [Nonempty M] [CompleteSpace M]
      {p : Price M K}, p.MetricLaw .trivial →
      ∀ e, W.Has (p.along e) →
      ∃ g, (∀ i x, x ∈ D → dist (g (u i x)) (e (b (u i x))) ≤ A) ∧
        ∀ i T, T ∈ tests → J * value (p.along (g ∘ u i)) T ≤ value H T + Real.log 2) :
    Nonempty (Layout H t tests W A Z J) := by
  let s := univ.biUnion (fun i => D.image (u i))
  let Y := W.B ⊕ s
  let π : Y → W.B := Sum.elim id (b ∘ Subtype.val)
  let mark (x : X) : Y := if h : x ∈ s then .inr ⟨x,h⟩ else .inl (b x)
  have proj x : π (mark x) = b x := by unfold mark; split <;> rfl
  have : Nonempty Y := ⟨.inl Classical.ofNonempty⟩
  refine ⟨⟨I,Y,Sum.inl,π, fun i => mark ∘ u i, ?_, ?_⟩⟩
  · intro q law respects mem small
    obtain ⟨M,_,_,seg,p,hp,r,d,eq⟩ := rules.extension sim law respects
    have := isCAT hp seg
    have : Nonempty M := ⟨d Classical.ofNonempty⟩
    subst q
    simp_rw [Price.along_along] at mem ⊢
    refine low hp r _ mem (d ∘ mark) ?_
    intro x
    simpa [Price.along_gap,hp.gap_eq,proj] using small (mark x)
  · intro v
    obtain ⟨M,_,_,seg,p,hp,e,eq⟩ := v.2.1.extension rfl
    have := isCAT hp seg
    have : Nonempty M := ⟨e Classical.ofNonempty⟩
    have nn : 0 ≤ W.move A v := by unfold Window.move; split; exact ha; exact W.pos.le
    obtain ⟨g,near,bound⟩ :
        ∃ g, (∀ i x, x ∈ D → dist (g (u i x)) (e (b (u i x))) ≤ W.move A v) ∧
          ∀ i T, T ∈ tests → J * value (p.along (g ∘ u i)) T ≤ value H T + Real.log 2 := by
      by_cases h : v ∈ W.U
      · rw [Window.move, ite_eq_left h]
        exact high hp e ⟨v,h,eq⟩
      · rw [Window.move, ite_eq_right h]
        let c : W.B := Classical.ofNonempty
        refine ⟨fun _ => e c, ?_, ?_⟩
        · intro i x _
          rw [← hp.gap_eq, ← Price.along_gap, eq]
          exact spectrum_gap v.2 _ _
        · intro i T _
          change _ * value (p.along (fun _ => e c)) T ≤ _
          rw [value_const hp.toLaw, mul_zero]
          exact add_nonneg (value_nonneg hh _) ln_pos.le
    let f : Y → M := Sum.elim e (g ∘ Subtype.val)
    refine ⟨p.along f, hp.toLaw.along f, (Price.along_along ..).trans eq, ?_, ?_⟩
    · intro y
      rw [Price.along_gap, hp.gap_eq]
      rcases y with x|⟨x,h⟩
      · exact (dist_self (e x)).trans_le nn
      · obtain ⟨i,_,h⟩ := mem_biUnion.mp h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        exact near i z hz
    · intro i T ht
      rw [Price.along_along, (feet T ht).congr hp.toLaw (g := g ∘ u i) ?_]
      · exact bound i T ht
      · intro x hx
        have : u i x ∈ s := mem_biUnion.mpr ⟨i,mem_univ _, mem_image_of_mem _ hx⟩
        simp [mark,this,f]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [Nontrivial X]

/-- First choose the movement budget A in the window, via the
upper stencil. Then the larger movement threshold Z for
the lower estimate can be given. Both independent of scale. -/
theorem layout [PlacementAPI] (rules : R.Rules) (sim : R.Simulation)
    (mini : H.ModularMinimal R) (hom : H.Homogeneous)
    (t : Test X K) (tests : Finset (Test X K)) :
    ∃ A, 0 ≤ A ∧ ∀ Z, 0 ≤ Z → ∃ W : Window R,
      ∀ J, 0 < J → Nonempty (Layout H t tests W A Z J) := by
  obtain ⟨A,ha,st⟩ := stencil mini.toMetricLaw hom tests le_rfl ln_pos
  refine ⟨A,ha,?_⟩
  intro Z hz
  obtain ⟨more,S,_,lo⟩ := lower mini hom t hz
  obtain ⟨D,C,_,feet⟩ := uniform_foot tests
  obtain ⟨B,hb,norm⟩ := cap D (‖·‖)
  obtain ⟨W,b,copy⟩ := window mini.toMetricLaw mini.respects (S+B+A) (tests ∪ more)
  refine ⟨W,?_⟩
  intro J hj
  obtain ⟨c,centers,lower⟩ := lo J hj
  apply draw rules sim mini.toLaw feet b ha (fun i w => c.z i + micro J w)
  · intro M _ _ _ _ p hp respects e mem g near
    have h := (copy hp mem).mono (S := S) (by linarith only [ha,hb]) subset_union_right
    exact lower hp respects (h.move hp near)
  · intro M _ _ _ _ p hp e mem
    obtain ⟨s,_,upper⟩ := st J hj
    have h := upper hp ((copy hp mem).mono le_rfl subset_union_left)
    refine ⟨s.smooth (e ∘ b), fun i x hx => (h _ ?_).1, fun i => (h _ ?_).2⟩
    · exact add_le_add ((norm_add_le ..).trans (add_le_add (centers i)
        ((norm_micro_le hj x).trans (norm x hx)))) le_rfl
    · exact add_le_add ((centers i).trans (le_add_of_nonneg_right hb)) le_rfl

end OAI.NumberTheory.Langlands.Tensor.HeightProof
