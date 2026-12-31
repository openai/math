module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
public import OAI.NumberTheory.Langlands.Win.WinRoom
import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Local coordinates

At each row the room of the window realization is the completion of
the scene. `W.readLocal Q` gives coordinates in this completion.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Extend by isometry from paired families of points. -/
public theorem isometry_of_families {X Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {x : Z → X} (y : Z → Y)
    (dx : DenseRange x) (d : ∀ z z', dist (y z) (y z') = dist (x z) (x z')) :
    ∃ f : X → Y, Isometry f ∧ ∀ z, f (x z) = y z := by
  let : PseudoMetricSpace Z := .induced x inferInstance
  have hx : Isometry x := Isometry.of_dist_eq (fun _ _ => rfl)
  have hy : Isometry y := Isometry.of_dist_eq d
  let dh := hx.isUniformInducing.isDenseInducing dx
  have e := dh.extend_eq hy.continuous
  have hc : Continuous (dh.extend y) :=
    (uniformContinuous_uniformly_extend hx.isUniformInducing dx hy.uniformContinuous).continuous
  refine ⟨_, Isometry.of_dist_eq ?_, e⟩
  exact dx.induction_on₂
    (isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd))
    (by intros; rw [e, e, d])

namespace Arrows.Scene.Windows

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows) {X : C}
  {r : ℝ} (Q : Win.Room (W.clock X) r)

include Q in
private theorem rate_eq : r = BT.mass (S.P X) := by
  simpa using ((Q.law.len (show (0 : ℝ) ≤ 1 from zero_le_one)).symm.trans
    ((W.law X).len zero_le_one))

/-- The pairs of points indexed by window subobjects. -/
private structure Index (W : S.Windows) (X : C) where
  a : ℝ
  b : ℝ
  u : Sb (W.win X a b)

private def src (z : Index W X) : S.P X :=
  (W.lens z.a z.b).read (X := X) z.u

private def dst (z : Index W X) : Q := Q.lift z.u

private theorem rk_dst (z : Index W X) :
    rk (dst W Q z) = rk (src W z) := by
  unfold dst src
  rw [Q.rk_lift, Sb.rk_eq, (W.lens _ _).len_sb, rate_eq W Q]
  ring

private theorem enlarge (z : Index W X) {c d}
    (h : c ≤ z.a) (k : z.a ≤ d) (l : z.b ≤ d) :
    ∃ v : Sb (W.win X c d),
      (W.lens c d).read (X := X) v = src W z ∧ Q.lift v = dst W Q z := by
  refine ⟨((W.win X).ch c d z.a d).pull
    (((W.win X).ch z.a z.b z.a d).push z.u), ?_, ?_⟩
  · rw [W.read_pull h le_rfl, W.read_push le_rfl l, src,
      sup_eq_left.mpr ((W.lens ..).anchor_le_read z.u)]
    exact inf_eq_left.mpr (((W.lens ..).read_le_anchor z.u).trans
      (S.anchor_mono _ ((max_le k l).trans (le_max_right ..))))
  · rw [Q.lift_pull h le_rfl (h.trans k), Q.lift_push le_rfl l, dst,
      sup_eq_left.mpr (Q.shift_le_lift _)]
    rw [inf_eq_left]
    rcases le_total z.a z.b with hz|hz
    · exact (Q.lift_le_shift hz z.u).trans (shift_mono le_rfl l)
    · rw [Q.lift_of_ge hz]
      exact shift_mono le_rfl k

private theorem gap_dst (z z' : Index W X) :
    gap (dst W Q z) (dst W Q z') = gap (src W z) (src W z') := by
  let c := min z.a z'.a
  let d := max (max z.a z.b) (max z'.a z'.b)
  have p : max z.a z.b ≤ d := le_max_left ..
  have p' : max z'.a z'.b ≤ d := le_max_right ..
  obtain ⟨v, e, k⟩ := W.enlarge Q z (c := c) (min_le_left ..) (le_of_max_le_left p)
    (le_of_max_le_right p)
  obtain ⟨v', e', k'⟩ := W.enlarge Q z' (c := c) (min_le_right ..) (le_of_max_le_left p')
    (le_of_max_le_right p')
  rw [← e, ← e', ← k, ← k', Q.gap_lift, gap, gap, ← Lens.read_inf,
    Sb.rk_eq, Sb.rk_eq, (W.lens c d).len_sb, (W.lens c d).len_sb]
  ring

private theorem exists_shift (z : Index W X) (s : ℝ) :
    ∃ z' : Index W X, src W z' = BT.shift (src W z) s ∧
      dst W Q z' = BT.shift (dst W Q z) s :=
  ⟨⟨_, _, (W.clock X).move s z.u⟩, W.read_move .., Q.lift_move ..⟩

private theorem dist_dst (z z' : Index W X) :
    dist (dst W Q z) (dst W Q z') = dist (src W z) (src W z') := by
  have aux (u v : Index W X) (s : ℝ) :
      gap (dst W Q u) (BT.shift (dst W Q v) s) = gap (src W u) (BT.shift (src W v) s) := by
    obtain ⟨v', h, k⟩ := W.exists_shift Q v s
    rw [← k, ← h, W.gap_dst]
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  simp_rw [aux]

private theorem dense_src : DenseRange (src W (X := X)) := by
  refine (dense_isScalarBound 0).mono ?_
  rintro x ⟨t, l, h⟩
  obtain ⟨u, rfl⟩ : x ∈ Set.range ((W.lens (-t) t).read (X := X)) := by
    rw [W.range_read]
    exact ⟨l, h.trans (S.anchor_mono X (le_max_right ..))⟩
  exact ⟨⟨_, _, u⟩, rfl⟩

/-- Local coordinates. -/
@[expose] public def readLocal : S.P X → Q :=
  Classical.epsilon fun f => Isometry f ∧
    ∀ ⦃a b⦄ (u : Sb (W.win X a b)), f ((W.lens a b).read (X := X) u) = Q.lift u

private theorem readLocal_spec : Isometry (W.readLocal Q) ∧
    ∀ ⦃a b⦄ (u : Sb (W.win X a b)),
      W.readLocal Q ((W.lens a b).read (X := X) u) = Q.lift u := by
  refine Classical.epsilon_spec (p := fun f => Isometry f ∧
    ∀ ⦃a b⦄ (u : Sb (W.win X a b)), f ((W.lens a b).read (X := X) u) = Q.lift u) ?_
  obtain ⟨f, h, e⟩ := isometry_of_families (dst W Q) (dense_src W) (dist_dst W Q)
  exact ⟨f, h, fun _ _ u => e ⟨_, _, u⟩⟩

private theorem readLocal_src (z : Index W X) :
    W.readLocal Q (W.src z) = W.dst Q z :=
  (readLocal_spec W Q).2 _

@[expose] public section

theorem isometry_readLocal : Isometry (W.readLocal Q) := (readLocal_spec W Q).1

@[simp] theorem dist_readLocal (x y : S.P X) :
    dist (W.readLocal Q x) (W.readLocal Q y) = dist x y :=
  (W.isometry_readLocal Q).dist_eq x y

theorem continuous_readLocal : Continuous (W.readLocal Q) :=
  (W.isometry_readLocal Q).continuous

theorem readLocal_read {a b} (u : Sb (W.win X a b)) :
    W.readLocal Q ((W.lens a b).read (X := X) u) = Q.lift u :=
  (readLocal_spec W Q).2 _

theorem readLocal_anchor (a : ℝ) :
    W.readLocal Q (S.anchor X a) = BT.shift 0 a := by
  rw [← (W.lens a a).read_bot, readLocal_read, Q.lift_bot]

@[simp] theorem readLocal_zero : W.readLocal Q 0 = 0 := by
  simpa using W.readLocal_anchor Q 0

theorem mass_local : BT.mass Q.Pt = BT.mass (S.P X) :=
  Q.mass.trans (rate_eq W Q)

theorem readLocal_shift (x : S.P X) (s : ℝ) :
    W.readLocal Q (BT.shift x s) = BT.shift (W.readLocal Q x) s := by
  refine (dense_src W).induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (W.continuous_readLocal Q).comp (BTMetric.isometry_shift _).continuous
  · exact (BTMetric.isometry_shift _).continuous.comp (W.continuous_readLocal Q)
  · intro z
    obtain ⟨z', h, k⟩ := W.exists_shift Q z s
    rw [← h, W.readLocal_src, W.readLocal_src, k]

theorem rk_readLocal (x : S.P X) :
    rk (W.readLocal Q x) = rk x := by
  refine (dense_src W).induction_on x
    (isClosed_eq (BTMetric.continuous_rk.comp (W.continuous_readLocal Q))
      BTMetric.continuous_rk) ?_
  intro z
  rw [W.readLocal_src, W.rk_dst]

theorem gap_readLocal (x y : S.P X) :
    gap (W.readLocal Q x) (W.readLocal Q y) = gap x y := by
  have hc := W.continuous_readLocal Q
  exact (dense_src W).induction_on₂
    (isClosed_eq (BTMetric.continuous_gap.comp
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))) BTMetric.continuous_gap)
    (fun _ _ => by rw [W.readLocal_src, W.readLocal_src, W.gap_dst]) x y

@[simp] theorem readLocal_le_readLocal {x y : S.P X} :
    W.readLocal Q x ≤ W.readLocal Q y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_readLocal, gap_eq_zero]

theorem monotone_readLocal : Monotone (W.readLocal Q) :=
  fun _ _ => (W.readLocal_le_readLocal Q).mpr

theorem readLocal_inf (x y : S.P X) :
    W.readLocal Q (x ⊓ y) = W.readLocal Q x ⊓ W.readLocal Q y := by
  have e := W.gap_readLocal Q x y
  rw [gap, gap, rk_readLocal] at e
  refine eq_of_le_of_rk_ge ((W.monotone_readLocal Q).map_inf_le x y) ?_
  rw [rk_readLocal, sub_right_inj.mp e]

theorem readLocal_sup (x y : S.P X) :
    W.readLocal Q (x ⊔ y) = W.readLocal Q x ⊔ W.readLocal Q y := by
  have e := rk_sup_add_rk_inf (W.readLocal Q x) (W.readLocal Q y)
  rw [← readLocal_inf, rk_readLocal, rk_readLocal, rk_readLocal, ← rk_sup_add_rk_inf] at e
  refine (eq_of_le_of_rk_ge ((W.monotone_readLocal Q).le_map_sup x y) ?_).symm
  rw [rk_readLocal, add_right_cancel e]

theorem read_cut_readLocal (x : S.P X) (a b : ℝ) :
    (W.lens a b).read (X := X) (Q.cut a b (W.readLocal Q x)) =
      x ⊓ S.anchor X b ⊔ S.anchor X a := by
  apply (W.isometry_readLocal Q).injective
  rw [readLocal_read, Q.lift_cut, readLocal_sup, readLocal_inf,
    readLocal_anchor, readLocal_anchor]

theorem exists_readLocal {y : Q} (h : IsScalarBound 0 y) :
    ∃ x, W.readLocal Q x = y := by
  obtain ⟨t, h, k⟩ := h
  exact ⟨_, (W.readLocal_read Q _).trans (Q.lift_cut_of_mem h k)⟩

theorem denseRange_readLocal : DenseRange (W.readLocal Q) :=
  (dense_isScalarBound 0).mono fun _ => W.exists_readLocal Q

theorem surjective_readLocal [CompleteSpace (S.P X)] :
    Function.Surjective (W.readLocal Q) :=
  fun y => ((W.isometry_readLocal Q).isClosedEmbedding.isClosed_range.closure_eq).le
    (W.denseRange_readLocal Q y)

end
end Arrows.Scene.Windows
end OAI.NumberTheory.Langlands
