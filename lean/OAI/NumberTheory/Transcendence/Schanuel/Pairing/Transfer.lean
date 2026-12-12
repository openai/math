module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Relaying disks

A span of W-isometric embeddings gives a comparison of disks in two spaces X and Y.
Approximate the boundary in X through the middle space. Lift/retract, then
send to Y, optionally cutting to a strip in the call space Y. All errors
are controlled by triangle inequalities and W-contractivity.
Used to pass afterglow disks back to the stable cloud in packet comparison.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Metric CAT ShiftedLattice

variable {E X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Explicit witness for proximity in metric amalgamation. -/
def Near (a : E → X) (b : E → Y) (δ : ℝ) (x : X) (y : Y) : Prop :=
  ∃ e, dist x (a e) + dist (b e) y ≤ δ

variable {a : E → X} {b : E → Y} {x x' : X} {y y' : Y} {δ δ' : ℝ}

namespace Near

lemma zero (a : E → X) (b : E → Y) (e : E) : Near a b 0 (a e) (b e) :=
  ⟨e, by simp⟩

lemma weaken (h : Near a b δ x y) (h' : δ ≤ δ') : Near a b δ' x y :=
  h.imp fun _ k => k.trans h'

lemma left (h : Near a b δ x y) (h' : dist x' x ≤ δ') : Near a b (δ' + δ) x' y :=
  h.imp fun _ k => (add_le_add_left (dist_triangle _ _ _) _).trans
    ((add_assoc ..).trans_le (add_le_add h' k))

lemma right (h : Near a b δ x y) (h' : dist y y' ≤ δ') : Near a b (δ + δ') x y' :=
  h.imp fun _ k => (add_le_add_right (dist_triangle _ _ _) _).trans
    ((add_assoc ..).symm.trans_le (add_le_add k h'))

end Near

variable [MetricSpace E]

lemma Near.compare (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist (dist x x') (dist y y') ≤ δ + δ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  calc
    _ ≤ dist x (a e) + dist x' (a f) + (dist (b e) y + dist (b f) y') := by
      apply (dist_triangle _ (dist e f) _).trans
      exact add_le_add (by rw [← ha.dist_eq]; exact dist_dist_dist_le ..)
        (by rw [← hb.dist_eq]; exact dist_dist_dist_le ..)
    _ ≤ _ := (add_add_add_comm ..).trans_le (add_le_add he hf)

lemma Near.chord [Space E] [Space X] [Space Y]
    (h : Near a b δ x y) (h' : Near a b δ x' y')
    (ha : Isometry a) (hb : Isometry b) (t : unitInterval) :
    Near a b δ (chord x x' t) (chord y y' t) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨CAT.chord e f t, ?_⟩
  rw [ha.map_chord, hb.map_chord]
  apply (add_le_add (dist_chord_le ..) (dist_chord_le ..)).trans
  rw [add_add_add_comm, ←mul_add, ←mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hf t.property.1)).trans_eq (by ring)

section

private lemma retract [Space E] [CompleteSpace E] [Nonempty E] [Space X] (ha : Isometry a) :
    ∃ p : C(X, E), ∀ x e, dist x (a (p x)) ≤ dist x (a e) ∧ dist (p x) e ≤ dist x (a e) := by
  have h := (Geoconvex.range_iso ha).projects
    ((completeSpace_iff_isComplete_range ha.isUniformInducing).mp inferInstance)
    (Set.range_nonempty a)
  choose p hp using fun x => (h x).mem
  have lp : LipschitzWith 1 p := .of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, ←ha.dist_eq, hp, hp]
    exact (h x).contract (h y)
  refine ⟨⟨p, lp.continuous⟩, fun x e => ?_⟩
  change dist x (a (p x)) ≤ _ ∧ dist (p x) e ≤ _
  rw [←ha.dist_eq, hp]
  exact ⟨(h x).dist_le (Set.mem_range_self _),
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans
      ((h x).sq_le (Set.mem_range_self e))) dist_nonneg⟩

variable [WSpace E] [WSpace X] [WSpace Y]
variable [Lattice Y] [Book Y] [Priced Y] [WOrder Y] [CompleteSpace Y]
variable {o : Y} {M : ℝ}

lemma strip_fill {u : C(Circle, Y)} (h : ∀ z, Strip (u z) o M) (z) : Strip (fill u z) o M := by
  unfold fill
  split_ifs
  · rw [←wCenter_const o]
    exact strip_wCenter (fun _ => h _)
  · exact h _
  · exact h _

variable [Space X] [Space E] [CompleteSpace E] [Nonempty E]

private lemma relayFills (ha : Isometry a) (aw : WMap a) (hb : Isometry b) (bw : WMap b)
    (hd : 0 ≤ δ) (hm : 0 ≤ M) {D : C(Circle, X)}
    (h : ∀ z, ∃ y, Strip y o M ∧ Near a b δ (D z) y) :
    ∃ G : C(Circle, Y), (∀ z, Strip (fill G z) o M) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, Near a b (3 * δ) (fill D z) (fill G z) := by
  obtain ⟨p, hp⟩ := retract ha
  let e := p.comp D
  let x := (ContinuousMap.mk a ha.continuous).comp e
  let y := (ContinuousMap.mk b hb.continuous).comp e
  let G := cut y o M
  have ex : dist D x ≤ δ := (ContinuousMap.dist_le hd).mpr fun z => by
    obtain ⟨_, _, w, hw⟩ := h z
    exact (hp (D z) w).1.trans ((le_add_of_nonneg_right dist_nonneg).trans hw)
  have ey : dist y G ≤ δ + δ := (ContinuousMap.dist_le (add_nonneg hd hd)).mpr fun z => by
    obtain ⟨u, us, w, hw⟩ := h z
    have hu : dist (y z) u ≤ δ := calc
      _ ≤ dist (b (p (D z))) (b w) + dist (b w) u := dist_triangle _ _ _
      _ ≤ _ := by rw [hb.dist_eq]; exact (add_le_add (hp (D z) w).2 le_rfl).trans hw
    apply (dist_triangle _ u _).trans (add_le_add hu ?_)
    rw [dist_comm, ←us.clip_eq]
    exact (dist_clip_le ..).trans (by simpa using hu)
  refine ⟨G, strip_fill (strip_cut y o hm), fun z hz => ⟨fill e z, ?_⟩⟩
  rw [aw.fill_map e x (fun _ => rfl) hz, bw.fill_map e y (fun _ => rfl) hz]
  exact (add_le_add ((dist_fill_le hz D x).trans ex) ((dist_fill_le hz y G).trans ey)).trans_eq
    (by ring)

/-- If an X-disk is approximated along the boundary by points of Y in a strip,
then the whole disk can be approximated by a single strip-valued disk.
The comparison is through the common space E. -/
theorem relay [DiskSpace Y] (ha : Isometry a) (aw : WMap a)
    (hb : Isometry b) (bw : WMap b) (hd : 0 ≤ δ) (hm : 0 ≤ M)
    {D : ℂ → X} (Dhol : WHolo D (closedBall 0 1))
    (h : ∀ z : Circle, ∃ y, Strip y o M ∧ Near a b δ (D z) y) :
    ∃ G : ℂ → Y, WHolo G (closedBall 0 1) ∧ (∀ z, Strip (G z) o M) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, Near a b (3 * δ) (D z) (G z) := by
  let d : C(Circle, X) :=
    ⟨fun z => D z, Dhol.continuousOn.comp_continuous (show Continuous (fun z : Circle =>
      (z:ℂ)) from continuous_subtype_val) fun z => sphere_subset_closedBall z.property⟩
  obtain ⟨G, s, n⟩ := relayFills ha aw hb bw hd hm (D:=d) h
  exact ⟨fill G, wholo_fill G, s, fun z hz => by
    rw [Dhol.eq_fill d (fun _ => rfl) hz]; exact n z hz⟩

end

lemma Near.left_le (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist x x' ≤ δ + δ' + dist y y' :=
  sub_le_iff_le_add.mp ((le_abs_self _).trans (h.compare h' ha hb))

lemma Near.right_le (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist y y' ≤ δ + δ' + dist x x' :=
  sub_le_iff_le_add.mp ((le_abs_self _).trans ((dist_comm ..).trans_le (h.compare h' ha hb)))

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
