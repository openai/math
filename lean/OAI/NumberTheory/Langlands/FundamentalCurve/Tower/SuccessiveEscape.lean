module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

/-!
# Successive-limit filter steps give escaping tuples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

omit [B.R.NeutralTensor] [Finite J] in
/-- Adjoin one **inner** limit to escaping placements on a subset of axes,
in which the new axis independently goes off to negative infinity.
Thus one can iterate from trivial zero or one-axis limits. -/
theorem successive_escape_step
    (z : I → K → J → T.Z) (v : I → J → T.Z)
    (l : Filter I) (m : Filter K)
    (s : Set J) (x : J)
    (h : T.Escapes (fun i (j : s) => v i j) l)
    (hz : ∀ i k j, j ∈ s → z i k j = v i j)
    (he : ∀ i, Tendsto (fun k => (z i k x).1.toAdd) m atBot) :
    T.Escapes (fun (i : I × K) (j : ↥(insert x s)) => z i.1 i.2 j)
      (l.curry m) := by
  let gap (y w : J) (i : I) (k : K) :=
    |(z i k y).1.toAdd - (z i k w).1.toAdd|
  have cross (y : J) (hy : y ∈ s) (i : I) :
      Tendsto (gap x y i) m atTop := by
    unfold gap
    simp_rw [fun k => hz i k y hy]
    refine tendsto_abs_atBot_atTop.comp (f := fun k => (z i k x).1.toAdd - (v i y).1.toAdd) ?_
    rw [tendsto_atBot]
    intro r
    simp_rw [sub_le_iff_le_add]
    exact (he i).eventually (eventually_le_atBot _)

  rintro ⟨y,hy⟩ ⟨w,hw⟩ hne
  apply tendsto_atTop.2
  intro r
  rw [eventually_curry_iff]
  change ∀ᶠ i in l, ∀ᶠ k in m, r ≤ gap y w i k
  rcases hy with rfl | hy <;> rcases hw with rfl | hw
  · exact (hne rfl).elim
  · exact Eventually.of_forall fun i => (cross w hw i).eventually (eventually_ge_atTop r)
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [(cross y hy i).eventually (eventually_ge_atTop r)] with k hk
    unfold gap
    rw [abs_sub_comm]
    exact hk
  · filter_upwards [(h ⟨_,hy⟩ ⟨_,hw⟩ (fun e => hne (Subtype.ext
      (congrArg (fun j : s => (j : J)) e)))).eventually (eventually_ge_atTop r)] with i hi
    refine Eventually.of_forall fun k => ?_
    unfold gap
    rw [hz i k y hy, hz i k w hw]
    exact hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
