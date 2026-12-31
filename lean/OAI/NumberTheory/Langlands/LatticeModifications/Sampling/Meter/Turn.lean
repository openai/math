module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.StressRaw

/-!
# Inferring stress from gate comparisons

Here the sweep hypothesis `Turns` is requested at two sorts of starts:
* constant start with next norm 1
* last-cut sequences whose next depths tend to zero through
  strictly positive values, with slack in earlier depths of that size.

In geometry both give coarse reductions off the next cut. Constant
starts will be perturbed along an auxiliary curve in a wing fiber
to access background-generic dense opens. At last-cut sequences
slack makes it possible to divide by the sweeping section at the
starting point, without requiring a fine reduction off the next cut;
strict positivity of depth will also let us access background-generic
opens directly (a nonconstant parameter). Thus in both cases it
should be enough to use one fixed background in the estimate for a
given challenge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter

open Set Filter Topology

variable {X : Type} {r : ℕ} (M : Meter X r) (u : X → ℝ) (b : ℝ)

/-- Strict-slack chord comparisons as furnished by through-annuli. -/
def Chords (C : Cone r) : Prop :=
  ∀ x ∈ C.dom, ∀ y ∈ C.dom, ∀ z, C.Level r z →
    ∀ a > (0 : ℝ), ∀ d > (0 : ℝ),
      (∀ i, a * x i + d * y i < (a+d) * z i) →
      a * M.F u b x + d * M.F u b y ≤ (a+d) * M.F u b z

/-- Sequences eligible for a turn along a residue curve. -/
structure Start (i : Fin r) (t : Fin r → ℝ) (x : ℕ → X) (k : ℝ) : Prop where
  size : (i.val + 1 = r ∧ ∀ n, M.read (x n) i < 1) ∨
    ∃ y, (x = fun _ => y) ∧ M.read y i = 1
  low : ∀ n, u (x n) < b
  pass : ∀ n, M.Pass t (x n)
  slack (n) : ∀ j, j < i → M.read (x n) j ≤ Real.exp (-t j) * M.read (x n) i
  next : Tendsto (fun n => M.read (x n) i) atTop (𝓝 1)
  limit : Tendsto (u ∘ x) atTop (𝓝 k)

/-- Gate sweep inequality. With D the degree of the cutting section
and B times D the cost of the omitted directions (sum of inverse lengths),
this is the star inequality with curvature budget q times D. -/
def Turns (C : Cone r) (q : ℝ) : Prop :=
  ∀ (i : Fin r) t, C.Level i.val t → ∀ x k, M.Start u b i t x k →
    ∃ B : ℝ, ∃ᶠ s in 𝓝[>] (0 : ℝ),
      M.F u b (Cone.step i.val t 1 s) ≤ k + (B * (k - M.F u b t) + q) * s

variable {M u b} {C : Cone r} {q : ℝ} {i : Fin r} {t : Fin r → ℝ}

lemma Start.const {x} (hl : u x < b) (hp : M.Pass t x) (hn : M.read x i = 1) :
    M.Start u b i t (fun _ => x) (u x) where
  size := Or.inr ⟨_,rfl,hn⟩
  low _ := hl
  pass _ := hp
  slack _ j _ := by simpa [hn] using hp j
  next := hn ▸ tendsto_const_nhds
  limit := tendsto_const_nhds

private lemma pass_advance {x} (hp : M.Pass t x) (hn : M.read x i < 1)
    (ht : t i = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), M.Pass (Cone.step i.val t 0 s) x := by
  have hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), M.read x i < Real.exp (-s) :=
    continuous_id'.neg.rexp.continuousWithinAt (lt_mem_nhds (by simpa))
  filter_upwards [hi] with s hs j
  by_cases hj : j.val = i.val
  · obtain rfl := Fin.ext hj
    simpa [Cone.step,ht] using hs.le
  · simpa [Cone.step,hj] using hp j

lemma Turns.advance (h : M.Turns u b C q) (hu : BddBelow (range u)) {z}
    (ht : C.Level i.val t) (hz : M.F u b t < z) :
    ∃ y, C.Level (i.val+1) y ∧ t ≤ y ∧ M.F u b y < z := by
  by_cases hb : b < z
  · obtain ⟨s,hs,hs'⟩ := ((ht.step i.isLt 0).and self_mem_nhdsWithin).exists
    exact ⟨_, hs, Cone.step_nonneg _ _ le_rfl (le_of_lt hs'), (M.stop hu ..).trans_lt hb⟩
  obtain ⟨x,hp,hxb,hxz⟩ := find hz (hz.trans_le (le_of_not_gt hb))
  rcases (M.le_one x i).lt_or_eq with hn|hn
  · obtain ⟨s,hs,hpass,hs'⟩ := ((ht.step i.isLt 0).and
      ((pass_advance hp hn (ht.zero le_rfl)).and self_mem_nhdsWithin)).exists
    exact ⟨_, hs, Cone.step_nonneg _ _ le_rfl (le_of_lt hs'),
      (M.F_le hu _ hpass).trans_lt hxz⟩
  obtain ⟨B,hB⟩ := h _ _ ht _ _ (.const hxb hp hn)
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), u x + (B * (u x - M.F u b t) + q) * s < z :=
    (continuous_const.add (continuous_const.mul continuous_id')).continuousWithinAt
      (gt_mem_nhds (by simpa))
  obtain ⟨s,hle,hz',hs,hs'⟩ := (hB.and_eventually (he.and
    ((ht.step i.isLt 1).and self_mem_nhdsWithin))).exists
  exact ⟨_,hs,Cone.step_nonneg _ _ zero_le_one (le_of_lt hs'),hle.trans_lt hz'⟩

lemma Turns.seed (h : M.Turns u b C q) (hu : BddBelow (range u))
    (hc : M.Chords u b C) : StressSeed C (M.F u b) where
  mono := (M.monotone hu b).monotoneOn _
  chord_lt hx hy hz _ _ ha hb := hc _ hx _ hy _ hz _ ha _ hb
  step hm hx _ := h.advance (i := ⟨_,hm⟩) hu hx

variable {vg : ℝ → Prop}

private lemma width (dense : Dense {w : Fin r → ℝ | ∀ j, vg (w j)})
    (last : i.val + 1 = r) (ht : C.Level i.val t)
    {y : Fin r → ℝ} (hy : ∀ j, t j < y j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w, (∀ j, vg (w j)) ∧ C.Level r w ∧ w ≤ y ∧
      w i < δ ∧ ∀ j, t j + w i ≤ w j := by
  have ti := ht.zero (i := i) le_rfl
  let P (w : Fin r → ℝ) := w i < δ ∧ ∀ j, w j < y j
  have hp : ∀ᶠ w in 𝓝 t, P w :=
    ((continuous_apply i).continuousAt.eventually (gt_mem_nhds (ti.trans_lt hδ))).and
      (eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
        (gt_mem_nhds (hy j)))
  obtain ⟨s,hs,hs',hs''⟩ := ((ht.step i.isLt 2).and
    (((Cone.tendsto_step i.val t 2).eventually hp.eventually_nhds).and self_mem_nhdsWithin)).exists
  change 0 < s at hs''
  rw [last] at hs
  have hslack : ∀ᶠ w in 𝓝 (Cone.step i.val t 2 s), ∀ j, t j + w i ≤ w j := by
    refine eventually_all.mpr fun j => ?_
    rcases eq_or_ne j i with rfl|ne
    · exact Eventually.of_forall fun _ => by simp [ti]
    have hj : j.val < i.val := by omega
    exact ((continuous_const.add (continuous_apply i)).continuousAt.eventually_lt
      (continuous_apply j).continuousAt (by simp [Cone.step,hj,ti]; linarith)).mono
        fun _ h => h.le
  obtain ⟨w,hw,hw',hw'',hs⟩ := ((mem_closure_iff_frequently.mp (dense _)).and_eventually
    (hs.eventually_full.and (hs'.and hslack))).exists
  exact ⟨_,hw,hw',fun j => (hw''.2 j).le,hw''.1,hs⟩

lemma exists_start (dense : Dense {w : Fin r → ℝ | ∀ j, vg (w j)})
    (hu : BddBelow (range u)) (ha : M.Accurate vg C u b)
    (hs : StressSeed C (M.F u b))
    (last : i.val + 1 = r) (ht : C.Level i.val t)
    (hb : M.F u b t < b) :
    ∃ x, M.Start u b i t x (M.F u b t) := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (n : ℕ) : ∃ x, u x < b ∧ u x < M.F u b t + δ n ∧ M.Pass t x ∧ M.read x i < 1 ∧
      Real.exp (-δ n) ≤ M.read x i ∧
      ∀ j, M.read x j ≤ Real.exp (-t j) * M.read x i := by
    obtain ⟨y,_,hy,hy'⟩ := hs.full_strict ht.mem (lt_min hb (lt_add_of_pos_right _ (pos n)))
    obtain ⟨w,hvg,hw,hwy,hwδ,hj⟩ := width dense last ht hy (pos n)
    obtain ⟨x,hx,hx'⟩ := ha _ hw hvg _ ((M.monotone hu b hwy).trans_lt hy') (min_le_left ..)
    have htw : t ≤ w := fun j =>
      (le_add_of_nonneg_right (hw.nonneg i)).trans (hj j)
    refine ⟨_,(lt_min_iff.mp hx').1,(lt_min_iff.mp hx').2,hx.pass.smaller htw,?_,?_,?_⟩
    · rw [hx i]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw.pos i.isLt))
    · rw [hx i]
      exact Real.exp_le_exp.mpr (neg_le_neg hwδ.le)
    intro j
    rw [hx i,hx j,← Real.exp_add,← neg_add]
    exact Real.exp_le_exp.mpr (neg_le_neg (hj j))
  choose x hx hδ hp rd hn hslack using h
  refine ⟨x,.inl ⟨last,rd⟩,hx,hp,fun n j _ => hslack n j,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim.neg.rexp)
      tendsto_const_nhds hn (fun n => M.le_one _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using lim.const_add (M.F u b t)) (fun n => M.F_le hu _ (hp n)) (fun n => (hδ n).le)

theorem Turns.sound (h : M.Turns u b C q)
    (dense : Dense {w : Fin r → ℝ | ∀ j, vg (w j)})
    (hq : 0 ≤ q) (hu : BddBelow (range u))
    (ha : M.Accurate vg C u b) (hc : M.Chords u b C) :
    M.Sound vg C q u b := by
  have hs := h.seed hu hc
  refine ⟨StressRaw.stress ⟨hs,hq,?_⟩,ha⟩
  intro hr t ht
  rcases lt_or_ge (M.F u b t) b with hb|hb
  case inr =>
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (M.stop hu ..).trans (hb.trans (le_add_of_nonneg_right (mul_nonneg hq hs.le)))
  obtain ⟨x,hx⟩ := exists_start (i := ⟨r-1,by omega⟩) dense hu ha hs
    (Nat.sub_add_cancel hr) ht hb
  obtain ⟨B,hB⟩ := h _ _ ht _ _ hx
  refine hB.mono fun s hs => ?_
  have he : Cone.step (r-1) t 1 s = fun i => t i + s := by
    ext i
    unfold Cone.step
    split_ifs <;> simp
    omega
  simpa [he] using hs

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter
