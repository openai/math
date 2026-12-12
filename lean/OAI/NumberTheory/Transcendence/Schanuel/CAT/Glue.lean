module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import Mathlib.Topology.MetricSpace.Gluing

/-! # Inter-space W distance over a link

Suppose two CAT W spaces X,Y contain isometric copies of a nonempty
CAT space Z, coherently for W centers (given loops related via a
loop in Z, the pair of centers again comes from Z).
The glue distance between X,Y respects center contraction:
the glue distance between two centers is at most the mean glue
distance. Used when Z comes from a mask.

For the proof we also give a simple continuous selection lemma for
open-geoconvex constraints. -/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.Glue
open Metric MeasureTheory Filter
open scoped Topology unitInterval

theorem continuous_choice {B Z : Type*}
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [MetricSpace Z] [Space Z] [Nonempty Z]
    (U : B → Set Z) (hn : ∀ b, (U b).Nonempty)
    (hg : ∀ b, Geoconvex (U b)) (ho : ∀ z, IsOpen {b | z ∈ U b}) :
    ∃ f : C(B,Z), ∀ b, f b ∈ U b := by
  let upgrade (s : Set B) := ∀ f : C(B,Z), ∃ g : C(B,Z),
    ∀ b, b ∈ s ∨ f b ∈ U b → g b ∈ U b
  suffices h : upgrade Set.univ by
    obtain ⟨f,hf⟩ := h (ContinuousMap.const _ (Classical.ofNonempty : Z))
    exact ⟨f, fun b => hf b (.inl trivial)⟩
  refine isCompact_univ.induction_on (p := upgrade) ?_ ?_ ?_ ?_
  · exact fun f => ⟨f, fun _ h => h.resolve_left id⟩
  · intro s t h ht f
    obtain ⟨g,hg⟩ := ht f
    exact ⟨g,fun b hb => hg b (hb.imp_left fun hb => h hb)⟩
  · intro s t hs ht f
    obtain ⟨g,hg⟩ := hs f
    obtain ⟨k,hk⟩ := ht g
    refine ⟨k, fun b hb => hk b ?_⟩
    rcases hb with (h|h)|h
    · exact .inr (hg b (.inl h))
    · exact .inl h
    · exact .inr (hg b (.inr h))
  · intro b _
    obtain ⟨z,hz⟩ := hn b
    obtain ⟨k,hk,ck,sk⟩ := exists_mem_nhds_isClosed_subset ((ho z).mem_nhds hz)
    obtain ⟨u,hu,hu',bd⟩ := exists_continuous_zero_one_of_isClosed
      (ho z).isClosed_compl ck (Set.disjoint_left.mpr (fun _ ha hb => ha (sk hb)))
    let t (b : B) : I := ⟨u b,bd b⟩
    have tc : Continuous t := u.continuous.subtype_mk _
    refine ⟨k,by simpa using hk, fun f =>
      ⟨⟨_,continuous_chord f.continuous (continuous_const (y := z)) tc⟩,fun c hc => ?_⟩⟩
    change chord (f c) z (t c) ∈ U c
    rcases hc with h | h
    · rw [show t c = 1 from Subtype.ext (hu' h),chord_one]
      exact sk h
    · by_cases hz : z ∈ U c
      · exact hg c h hz _
      · rw [show t c = 0 from Subtype.ext (hu hz),chord_zero]
        exact h

variable {X Y Z : Type*}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [Nonempty Z] {f : Z → X} {g : Z → Y} (hf : Isometry f) (hg : Isometry g)

def jump (x : X) (y : Y) : ℝ := dist (toGlueL hf hg x) (toGlueR hf hg y)

private def cost (f : Z → X) (g : Z → Y) (x : X) (y : Y) (z : Z) :=
  dist x (f z) + dist y (g z)

private lemma jump_eq (x : X) (y : Y) :
    jump hf hg x y = ⨅ z, cost f g x y z := by
  change glueDist f g 0 (.inl x) (.inr y) = _
  simp [glueDist,cost]

lemma continuous_jump : Continuous (Function.uncurry (jump hf hg)) :=
  ((toGlueL_isometry hf hg).continuous.comp continuous_fst).dist
    ((toGlueR_isometry hf hg).continuous.comp continuous_snd)

private lemma jump_le (x : X) (y : Y) (z : Z) :
    jump hf hg x y ≤ cost f g x y z := by
  rw [jump_eq]
  exact ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => by unfold cost; positivity⟩ z

lemma jump_right (x : X) (z : Z) : jump hf hg x (g z) = dist x (f z) := by
  rw [jump, ← (show toGlueL hf hg (f z) = toGlueR hf hg (g z)
    from congrFun (toGlue_commute hf hg) z), (toGlueL_isometry hf hg).dist_eq]

private lemma approxJump (x : X) (y : Y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, cost f g x y z < jump hf hg x y + ε := by
  rw [jump_eq]
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ he)

include hf hg
variable [Space X] [Space Y] [Space Z]

omit [Nonempty Z] in
private lemma cost_chord (x x' : X) (y y' : Y) (z z' : Z) (t : I) :
    cost f g (chord x x' t) (chord y y' t) (chord z z' t) ≤
      (1 - (t : ℝ)) * cost f g x y z + t * cost f g x' y' z' := by
  unfold cost
  rw [hf.map_chord,hg.map_chord]
  linear_combination dist_chord_le x x' (f z) (f z') t +
    dist_chord_le y y' (g z) (g z') t

lemma jump_chord (x x' : X) (y y' : Y) (t : I) :
    jump hf hg (chord x x' t) (chord y y' t) ≤
      (1 - (t : ℝ)) * jump hf hg x y + t * jump hf hg x' y' := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨z,hz⟩ := approxJump hf hg x y he
  obtain ⟨z',hz'⟩ := approxJump hf hg x' y' he
  apply ((jump_le hf hg _ _ _).trans (cost_chord hf hg x x' y y' z z' t)).trans
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  linear_combination (1 - (t : ℝ)) * hz.le + (t : ℝ) * hz'.le

variable [WSpace X] [WSpace Y]

theorem jump_center
    (wc : ∀ w : C(Circle,Z), ∃ z : Z,
      f z = wCenter ⟨_, hf.continuous.comp w.continuous⟩ ∧
      g z = wCenter ⟨_, hg.continuous.comp w.continuous⟩)
    (u : C(Circle,X)) (v : C(Circle,Y)) :
    jump hf hg (wCenter u) (wCenter v) ≤ ∫ a, jump hf hg (u a) (v a) ∂circleMeasure := by
  let d (a : Circle) := jump hf hg (u a) (v a)
  have dc : Continuous d := (continuous_jump hf hg).comp
    (u.continuous.prodMk v.continuous)
  apply le_of_forall_pos_le_add
  intro ε he
  let U (a : Circle) := {z | cost f g (u a) (v a) z < d a + ε}
  have c (a : Circle) : Geoconvex (U a) := by
    intro z hz z' hz' t
    simp only [U, Set.mem_ofPred_eq] at hz hz' ⊢
    rw [← chord_same (u a) t, ← chord_same (v a) t]
    apply (cost_chord hf hg ..).trans_lt
    rcases le_total (cost f g (u a) (v a) z) (cost f g (u a) (v a) z') with h|h
    · apply lt_of_le_of_lt _ hz'
      nlinarith [t.property.2]
    · apply lt_of_le_of_lt _ hz
      nlinarith [t.property.1]
  obtain ⟨w,hw⟩ := continuous_choice U (fun _ => approxJump hf hg _ _ he) c
    (fun _ => isOpen_lt ((u.continuous.dist continuous_const).add
      (v.continuous.dist continuous_const)) (dc.add continuous_const))
  obtain ⟨z,hz,hz'⟩ := wc w
  apply (jump_le hf hg _ _ z).trans
  rw [cost,hz,hz']
  apply (add_le_add (dist_wCenter_le ..) (dist_wCenter_le ..)).trans
  have iu := loop_integrable (u.continuous.dist (hf.continuous.comp w.continuous))
  have iv := loop_integrable (v.continuous.dist (hg.continuous.comp w.continuous))
  refine Eq.le (integral_add iu iv).symm |>.trans ?_
  refine (integral_mono (iu.add iv) (loop_integrable (dc.add (continuous_const (y := ε))))
    (fun a => le_of_lt (hw a))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (loop_integrable dc) (integrable_const _)]
  simp [d]
