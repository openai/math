module

import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration

/-!
# Boundary relations

An active family consists of paired samples with nonnegative bounds. A
family is relevant if every sufficiently large shift makes it active.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

noncomputable section

open Filter Topology
open StateSpace Circuit CAT Growth
open scoped NNReal unitInterval

variable {ι J : Type} {R : DiagramScale ι J} {L : Lens ι}
  {c : Calibration R L} {X Y Q K : Wire R}

structure Active (c : Calibration R L) {X : Wire R} (x : X.Family L.Phase) : Prop where
  pos : Positive x
  paired : c.Paired X x

variable [StateSpace.Facts] {x : X.Family L.Phase}

lemma active_anchor (c : Calibration R L) (X : Wire R) {t : ℝ} (ht : 0 ≤ t) :
    Active c (X := X) (fun j i _ => (R.arena j i).anchor (X.lab i) t) :=
  ⟨⟨_, fun _ _ _ => caps_anchor _ ht le_rfl⟩, c.anchor X t ht⟩

lemma Active.pack {y : Y.Family L.Phase} (hx : Active c x) (hy : Active c y) :
    Active c (X := X.prod Y) (fun j i p => x j i p ⊠ y j i p) := by
  refine ⟨?_, (c.tensor _ _ _ _ hx.pos hy.pos).2 ⟨hx.paired, hy.paired⟩⟩
  obtain ⟨_, hu⟩ := hx.pos
  obtain ⟨_, hv⟩ := hy.pos
  exact ⟨_, fun j i p => ((hu j i p).mono le_rfl (le_max_left ..)).pack
    ((hv j i p).mono le_rfl (le_max_right ..))⟩

lemma Active.chord {y : X.Family L.Phase} (hx : Active c x) (hy : Active c y) (t : I) :
    Active c (X := X) (fun j i p => chord (x j i p) (y j i p) t) := by
  refine ⟨?_, c.chord _ _ _ _ hx.pos hy.pos hx.paired hy.paired⟩
  obtain ⟨_, hu⟩ := hx.pos
  obtain ⟨_, hv⟩ := hy.pos
  exact ⟨_, fun j i p => ((hu j i p).mono le_rfl (le_max_left ..)).chord
    ((hv j i p).mono le_rfl (le_max_right ..)) _⟩

lemma Active.run (hx : Active c x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    Active c (X := Y) (fun j i p => run (e (R.k i)).toEquiv (x j i p)) := by
  refine ⟨?_, c.run _ _ _ e hx.pos hx.paired⟩
  obtain ⟨_, hu⟩ := hx.pos
  exact ⟨_, fun j i p => (hu j i p).run _⟩

/-! ## Flow by chords -/

omit [StateSpace.Facts] in
lemma chord_bound {Z : Type*} [MetricSpace Z] [Space Z] [CompleteSpace Z]
    (r : Ray Z) (a x : Z) (s v : ℝ≥0) (t : I)
    (h : (s : ℝ) = t * (v : ℝ)) :
    dist (r.flow s x) (CAT.chord x (r.flow v a) t) ≤ t * dist x a := by
  have e : CAT.chord x (r.flow v x) t = r.flow s x := by
    apply r.eq_flow
    · rw [dist_comm, dist_chord_left, Ray.dist_flow, h, mul_assoc]
    · apply (r.bus_chord ..).trans
      rw [Ray.bus_flow, h]
      exact le_of_eq (by ring)
  rw [← e]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (r.dist_flow_le ..) t.2.1)

omit [StateSpace.Facts] in
lemma tiny (C : ℝ) (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : I) (v : ℝ≥0), (s : ℝ) = t * (v : ℝ) ∧ (t : ℝ) ^ 2 * C ≤ ε := by
  have : ∀ᶠ x : ℝ in 𝓝 0, x ^ 2 * C < ε :=
    (continuousAt_id.pow 2 |>.mul_const C).eventually (gt_mem_nhds (by simpa))
  obtain ⟨t, ⟨ht, h1⟩, hp⟩ := ((this.and (gt_mem_nhds zero_lt_one)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
  change 0 < t at hp
  exact ⟨⟨t, hp.le, le_of_lt h1⟩, ⟨s / t, by positivity⟩, (mul_div_cancel₀ _ hp.ne').symm, ht.le⟩

lemma cold_bound (X : Wire R) (u : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in R.U, ∀ (A : StateSpace) (x : A (X.lab i)), Caps 0 u x →
      R.weight i * dist x (A.anchor _ 0) ^ 2 ≤ C := by
  obtain ⟨D, hD⟩ := X.narrow
  use u ^ 2 * D
  filter_upwards [hD] with i hi
  intro A x hx
  have hu := hx.ordered
  have hw := R.nonneg i
  have e : R.weight i * width (X.lab i) ≤ D := hi
  linear_combination R.weight i * hx.dist_lower +
    R.weight i * u * Upper.length_le hx.upper + u ^ 2 * e

omit [StateSpace.Facts] in
lemma triangle {x y z : X.Family L.Phase} {ε : ℝ}
    (h : Close x y (ε / 4)) (g : Close y z (ε / 4)) : Close x z ε := by
  intro j
  filter_upwards [h j, g j] with i h g
  intro p
  have := pow_le_pow_left₀ dist_nonneg (dist_triangle (x j i p) (y j i p) (z j i p)) 2
  have hw := R.nonneg i
  linear_combination R.weight i * this + 2 * h p + 2 * g p +
    R.weight i * sq_nonneg (dist (x j i p) (y j i p) - dist (y j i p) (z j i p))

lemma Active.flow (hx : Active c x)
    (r : ∀ j i, Ray ((R.arena j i) (X.lab i)))
    (hr : ∀ v, Active c (X := X) (fun j i _ =>
      (r j i).flow v ((R.arena j i).anchor _ 0)))
    (s : ℝ≥0) {y : X.Family L.Phase} (hy : Positive y)
    (he : ∀ ε : ℝ, 0 < ε → Close y (fun j i p => (r j i).flow s (x j i p)) ε) :
    Active c y := by
  refine ⟨hy, c.approx _ _ hy ?_⟩
  intro ε hε
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨u, hu⟩ := hx.pos
  obtain ⟨C, hc⟩ := cold_bound X u
  obtain ⟨t, v, hm, ht⟩ := tiny C s he'
  have hp := hx.chord (hr v) t
  refine ⟨_, hp.pos, hp.paired, triangle (L := L) (he _ he') ?_⟩
  intro j
  filter_upwards [hc] with i hc
  intro p
  have e := pow_le_pow_left₀ dist_nonneg
    (chord_bound (r j i) ((R.arena j i).anchor _ 0) (x j i p) s v t hm) 2
  apply le_trans _ ht
  have hw := R.nonneg i
  linear_combination R.weight i * e + (t : ℝ) ^ 2 * hc _ _ (hu j i p)

/-! ## Relevance -/

def raiseBy {A : Type} (x : X.Family A) (s : ℝ) : X.Family A :=
  fun j i p => (R.arena j i).shift (x j i p) s

def Relevant (c : Calibration R L) {X : Wire R} (x : X.Family L.Phase) : Prop :=
  ∀ᶠ s : ℝ in atTop, Active c (raiseBy x s)

lemma Active.relevant (hx : Active c x) : Relevant c x := by
  filter_upwards [eventually_ge_atTop 0] with s hs
  refine hx.flow (fun j i => ((R.arena j i).anchorLine _).pos) ?_ s.toNNReal ?_ ?_
  · intro v
    simp_rw [← Line.shift_pos, ← StateSpace.shift_def, StateSpace.shift_anchor, zero_add]
    exact active_anchor c X v.coe_nonneg
  · obtain ⟨_, hu⟩ := hx.pos
    exact ⟨_, fun j i p => ((hu j i p).shift s).mono (by simpa) le_rfl⟩
  · intro ε hε j
    filter_upwards with i p
    rw [← Line.shift_pos, ← StateSpace.shift_def]
    rw [Real.coe_toNNReal _ hs, raiseBy, dist_self]
    simpa using hε.le

lemma relevant_anchor (c : Calibration R L) (X : Wire R) (t : ℝ) :
    Relevant c (X := X) (fun j i _ => (R.arena j i).anchor _ t) := by
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  unfold raiseBy
  simp only [shift_anchor]
  exact active_anchor c X (by linarith)

omit [StateSpace.Facts] in
lemma relevant_raise (s : ℝ) :
    Relevant c (raiseBy x s) ↔ Relevant c x := by
  unfold Relevant raiseBy
  simp_rw [shift_shift, add_comm s]
  conv_rhs => rw [← map_add_atTop_eq s, eventually_map]

lemma Relevant.pack {y : Y.Family L.Phase} (hx : Relevant c x) (hy : Relevant c y) :
    Relevant c (X := X.prod Y) (fun j i p => x j i p ⊠ y j i p) := by
  filter_upwards [hx, hy] with s hx hy
  unfold raiseBy
  convert hx.pack hy using 1
  ext j i p
  exact StateSpace.shift_pack ..

lemma Relevant.run (hx : Relevant c x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    Relevant c (X := Y) (fun j i p => run (e (R.k i)).toEquiv (x j i p)) := by
  filter_upwards [hx] with s hx
  unfold raiseBy
  simp only [← StateSpace.run_shift]
  exact hx.run Y e

/-! ## Phase uniformity -/

variable {a : X.States (Prod.fst (β := ι → L.Phase))}

lemma samples_raise (ha : Samples x a) (s : ℝ) :
    Samples (raiseBy x s) (fun p => LimitState.shift (a p) s) :=
  fun j p => (ha j p).shift s

omit [StateSpace.Facts] in
lemma tags {A : Type} {P : ι → A → Prop} {F : Filter ι}
    (h : ∀ p : ι → A, ∀ᶠ i in F, P i (p i)) :
    ∀ᶠ i in F, ∀ a, P i a := by
  rcases isEmpty_or_nonempty A with hemp | _
  · exact .of_forall fun _ a => (hemp.false a).elim
  have claim (i : ι) : ∃ a : A, P i a → ∀ b, P i b := by
    by_cases g : ∀ b, P i b
    · exact ⟨Classical.ofNonempty, fun _ => g⟩
    obtain ⟨a, ha⟩ := not_forall.mp g
    exact ⟨a, fun h => (ha h).elim⟩
  choose p hp using claim
  exact (h p).mono hp

lemma small_displacement {y : X.Family L.Phase}
    (hx : Samples x a) (hy : Samples y a) (j : J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in R.U, ∀ p, R.weight i * displacement id (x j i p) (y j i p) ^ 2 ≤ ε := by
  apply tags
  intro p
  obtain ⟨l, u, hl, hu⟩ := (hx j p).live.bounded.pair (hy j p).live.bounded
  have e : R.eval (fun i => defect id (x j i (p i)) (y j i (p i))) = 0 :=
    ((hy j p).equivalent (hx j p)).le
  have e' : R.eval (fun i =>
      2 * (u-l) * defect id (x j i (p i)) (y j i (p i))) = 0 := by
    rw [R.eval_const_mul, e, mul_zero]
  filter_upwards [hl, hu, (R.eval_eq_zero_iff.mp e').eventually (gt_mem_nhds hε)]
    with i hl hu he
  apply le_trans _ (le_of_lt he)
  exact mul_le_mul_of_nonneg_left
    (displacement_sq_le id hl.lower hu.upper hl.ordered) (R.nonneg i)

lemma close_samples {y : X.Family L.Phase}
    (hx : Samples x a) (hy : Samples y a) {ε : ℝ} (hε : 0 < ε) :
    Close x y ε := by
  intro j
  have e : 0 < ε / 9 := by positivity
  filter_upwards [small_displacement hx hy j e, small_displacement hy hx j e] with i hi gi
  intro p
  have h := pow_le_pow_left₀ dist_nonneg
    (dist_le_displacement (x j i p) (y j i p)) 2
  have w := R.nonneg i
  linear_combination R.weight i * h + 6 * hi p + 3 * gi p +
    2 * R.weight i *
      sq_nonneg (displacement id (x j i p) (y j i p) - displacement id (y j i p) (x j i p))

lemma Relevant.change (hx : Relevant c x) {y : X.Family L.Phase} {l u : ℝ}
    (hy : ∀ j i p, Caps l u (y j i p))
    (hxa : Samples x a) (hya : Samples y a) :
    Relevant c y := by
  filter_upwards [hx, eventually_ge_atTop (-l)] with s h hs
  have hp : Positive (raiseBy y s) :=
    ⟨_, fun j i p => ((hy j i p).shift s).mono (by linarith) le_rfl⟩
  exact ⟨hp, c.approx _ _ hp fun _ hε =>
    ⟨_, h.pos, h.paired,
      close_samples (samples_raise hya s) (samples_raise hxa s) hε⟩⟩

/-! ## Grade -/

abbrev Chart (X Q K : Wire R) := ∀ k, X k ≃+ Q k × K k

def Chart.atI (e : Chart X Q K) (i : ι) : X.lab i ≃ Q.lab i × K.lab i :=
  (e (R.k i)).toEquiv

omit [StateSpace.Facts] in
lemma Chart.tile (e : Chart X Q K) : Tile e.atI :=
  fun _ => GoodChart.of_addEquiv _

def Chart.quot (e : Chart X Q K) {A : Type}
    (x : X.Family A) : Q.Family A :=
  fun j i p => gradeQuotient (e.atI i) (x j i p)

def Chart.ker (e : Chart X Q K) {A : Type}
    (x : X.Family A) : K.Family A :=
  fun j i p => gradeKernel (e.atI i) (x j i p)

/-- The flow to the quotient end sends cold to an active reference pair. -/
lemma active_raise_anchor (c : Calibration R L) (Q K : Wire R) (v : ℝ≥0) :
    Active c (X := Q.prod K) (fun j i _ =>
      StateSpace.raise v ((R.arena j i).anchor (Q.lab i × K.lab i) 0)) := by
  simp only [anchor_prod, raise_pack, shift_anchor, zero_add]
  exact (active_anchor c Q v.coe_nonneg).pack (active_anchor c K le_rfl)

/-- Extraction from the split product. -/
lemma split_relevant (t : ℝ)
    {q : Q.Family L.Phase} {k : K.Family L.Phase}
    (hq : Positive (raiseBy q t)) (hk : Positive k)
    (ha : Active c (X := Q.prod K) (fun j i p => raiseBy q t j i p ⊠ k j i p)) :
    Relevant c q ∧ Relevant c k := by
  obtain ⟨h, g⟩ := (c.tensor _ _ _ _ hq hk).1 ha.paired
  rw [← relevant_raise t]
  exact ⟨Active.relevant ⟨hq, h⟩, Active.relevant ⟨hk, g⟩⟩

lemma Active.grade (hx : Active c x) (ha : Samples x a) (e : Chart X Q K) :
    Relevant c (e.quot x) ∧ Relevant c (e.ker x) := by
  obtain ⟨u, hu⟩ := hx.pos
  let t : ℝ≥0 := u.toNNReal
  have ht : u - 0 ≤ (t : ℝ) := by simp [t, Real.coe_toNNReal']
  have hq (j i p) : Caps 0 (u + t) (raiseBy (e.quot x) t j i p) :=
    (((hu j i p).gradeQuotient (e.tile i)).shift _).mono (by simp) le_rfl
  have hk (j i p) : Caps 0 (u + t) (e.ker x j i p) :=
    ((hu j i p).gradeKernel (e.tile i)).mono le_rfl (le_add_of_nonneg_right t.coe_nonneg)
  refine split_relevant t ⟨_, hq⟩ ⟨_, hk⟩ ?_
  refine (hx.run (Q.prod K) e).flow
    (fun j i => (R.arena j i).readRay Prod.fst) (active_raise_anchor c Q K)
    t ⟨_, fun j i p => (hq j i p).pack (hk j i p)⟩ ?_
  intro ε hε j
  filter_upwards [small_displacement ha ha j (show 0 < ε / 36 by positivity)] with i hi
  intro p
  rw [dist_comm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (separation (e.tile i) (hu j i p) ht) _) (R.nonneg i)).trans ?_
  linear_combination 36 * hi p

lemma Relevant.grade (hx : Relevant c x) (ha : Samples x a) (e : Chart X Q K) :
    Relevant c (e.quot x) ∧ Relevant c (e.ker x) := by
  obtain ⟨s, hs⟩ := Eventually.exists hx
  have h := hs.grade (samples_raise ha s) e
  have hq : e.quot (raiseBy x s) = raiseBy (e.quot x) s := by
    funext j i p; exact gradeQuotient_shift ..
  have hk : e.ker (raiseBy x s) = raiseBy (e.ker x) s := by
    funext j i p; exact gradeKernel_shift ..
  rwa [hq, hk, relevant_raise, relevant_raise] at h

/-- Families realized by relevant samples. -/
def boundary (c : Calibration R L) : PP R (L.Tests J) Prod.fst where
  Related _ a := ∃ x, Relevant c x ∧ Samples x a
  anchor X t := ⟨_, relevant_anchor c X t, fun _ _ => StateFamily.represents_anchor _ _ _⟩
  shift := by
    rintro X a ⟨x, hx, ha⟩ s
    exact ⟨_, (relevant_raise s).2 hx, samples_raise ha s⟩
  pack := by
    rintro X Y a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    exact ⟨_, hx.pack hy, fun j p => (ha j p).pack (hb j p)⟩
  gradeQuotient := by
    rintro X a ⟨x, hx, ha⟩ Q K (e : Chart X Q K)
    exact ⟨_, (hx.grade ha e).1, fun j p => (ha j p).gradeQuotient e.tile⟩
  gradeKernel := by
    rintro X a ⟨x, hx, ha⟩ Q K (e : Chart X Q K)
    exact ⟨_, (hx.grade ha e).2, fun j p => (ha j p).gradeKernel e.tile⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof
