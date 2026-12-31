module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps

/-!
# Cell and orbit rotations

A criterion for `Frame.Paint.Leaf` from an abstract change-of-gates law.
This abstracts one part of the leaf cost in angular synthesis (§72.9
to §§73.3–4). Zones consist of patches (think: cells of a base mesh) and
orbits (think: contacts at infinity). If a rotation on the patch mesh is
well approximated by rotations constant per orbit (for each evaluation),
the rotation comes with a price. Geometry supplies the appropriate rotations.
Expose just this: any patch, and similarly any orbit, admits **one** rotation
working on every fine pane it meets (for orbits: every pane whose closed
support it meets). No frequent measurable choices or continuity hypotheses
in the criterion, as long as the orbit relations are closed.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Tiles Real Set _root_.MeasureTheory

@[expose] section

/-- The two families of regions where one can find simultaneous rotations. -/
structure Zones (K : Sky) where
  patch : Set (Set K.Z)
  walks : Set (Setoid K.Z)

namespace Zones

variable {K : Sky} {S : Static} (d : Zones K)

/-- Closed orbit relations. -/
def Realizable : Prop :=
  ∀ r ∈ d.walks, IsClosed {v : K.Z × K.Z | r.r v.1 v.2}

/-- A pixel partitioned by orbits: no orbit through two pieces.
Uses literal supports. -/
def ByOrbit {X : Shape K} (q : Pixel X) (r : Setoid K.Z) : Prop :=
  ∃ f : K.Z → q.pane,
    (∀ i, MeasurableSet {z | f z = i}) ∧
    (∀ z z', r.r z z' → f z = f z') ∧
    ∀ i z, (q.shape i).thick z ≠ 0 → f z = i

variable {X : Shape K}


/-- Ability to solve `ok` locally on identifying regions. -/
structure Mobile (p : Pixel X) {U : Type} (ok : p.pane → U → Prop) : Prop where
  patchwise (t : Set K.Z) (ht : t ∈ d.patch) :
    ∃ u : U, ∀ i z, z ∈ t → (p.shape i).thick z ≠ 0 → ok i u
  orbit (r : Setoid K.Z) (hr : r ∈ d.walks) (z : K.Z) :
    ∃ u : U, ∀ i z', r.r z z' → z' ∈ tsupport (p.shape i).thick.toFun → ok i u

/-- Price law via orbit approximation. Hypothesis: bounded flag,
rotation by cell, and, for every walk relation, a nearby rotation by orbit.
Conclusion: fee after rotation by cell is not much higher.

`P`: resolution parameter; `m`: polynomial control.
`e`: fee unit, e.g. `b.cost s m`. -/
def Pays (F : Surface K S) (X : Shape K) (P : ℝ) (m : ℕ) (e : ℝ) : Prop :=
  ∃ (q : Pixel X) (gap : q.pane),
    q.wt gap ≤ exp (-P) / 4 ∧
    (∀ i ≠ gap, ∃ t ∈ d.patch, ∀ z, (q.shape i).thick z ≠ 0 → z ∈ t) ∧

    ∀ {A : Alphabet} (R η : ℝ), 0 ≤ R → 0 ≤ η →
      ∀ (x : (F.slot X).Flag A), x.InRange (-R) R →
      ∀ g : q.pane → Equiv.Perm A, g gap = 1 →
        (∀ r ∈ d.walks, ∃ (p : Pixel X) (h : p.pane → Equiv.Perm A),
          ByOrbit p r ∧
          (q.rotate g x).d1 (p.rotate h x) ≤ 4 * η + R * exp (-P)) →
        (F.fee X).toll R (q.rotate g x) ≤
          (F.fee X).toll R x + ↑(e * (R + P ^ m * η))

end Zones
end
namespace Zones

variable {K : Sky} {d : Zones K} {X : Shape K}

/-- Saturation of a compact set for any walk relation is measurable. -/
private theorem sat (hd : d.Realizable) {r : Setoid K.Z} (hr : r ∈ d.walks)
    {s : Set K.Z} (hs : IsCompact s) :
    MeasurableSet {z | ∃ y ∈ s, r.r z y} := by
  have := isCompact_iff_compactSpace.mp hs
  let t := {p : K.Z × s | r.r p.1 p.2.val}
  have he : {z | ∃ y ∈ s, r.r z y} = Prod.fst '' t := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(z, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨y, y.2, h⟩
  have ht : IsClosed t := (hd r hr).preimage
    (f := fun p : K.Z × s => (p.1, p.2.val)) (by fun_prop)
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ ht).measurableSet

private def cells {ι : Type} [Fintype ι] [Nonempty ι] (X : Shape K)
    (f : K.Z → ι) (hf : ∀ i, MeasurableSet {z | f z = i}) : Pixel X where
  pane := ι
  shape i := ⟨X.side, X.thick.restrict (hf i)⟩
  partition := {
    side := fun _ => rfl
    mask := fun i => .of_forall fun z => by
      by_cases h : f z = i <;> simp [h]
    ae := .of_forall fun z => by
      rw [Fintype.sum_eq_single (f z)]
      · simp
      · intro i h
        simp [Ne.symm h]
  }

private theorem at_cells {ι : Type} [Fintype ι] [Nonempty ι]
    (f : K.Z → ι) (hf : ∀ i, MeasurableSet {z | f z = i})
    (i : ι) (z : K.Z) (h : ((cells X f hf).shape i).thick z ≠ 0) : f z = i := by
  by_contra hne
  simp [cells, hne] at h

variable {p : Pixel X} {U : Type} {ok : p.pane → U → Prop}

/-- A finite partition by orbits on which the requirement can be solved.
Use panes grouped by the orbit saturations of their closed supports. -/
theorem orbit_partition (hd : d.Realizable) (hm : d.Mobile p ok)
    {r : Setoid K.Z} (hr : r ∈ d.walks) :
    ∃ (q : Pixel X), ByOrbit q r ∧
      ∀ j : q.pane, ∃ u, ∀ i z,
        (q.shape j).thick z ≠ 0 → (p.shape i).thick z ≠ 0 → ok i u := by
  classical

  let s i := tsupport (p.shape i).thick.toFun
  let t i := {z | ∃ y ∈ s i, r.r z y}
  let f (z : K.Z) (i : p.pane) := if z ∈ t i then true else false
  have hf : ∀ j, MeasurableSet {z | f z = j} := by
    have hm' : Measurable f := by
      refine Measurable.of_eval (fun i => ?_)
      have ht : MeasurableSet (t i) := sat hd hr (p.shape i).thick.hasCompactSupport
      exact Measurable.ite (p := fun z => z ∈ t i) ht measurable_const measurable_const
    intro j
    exact (measurableSet_singleton _).preimage hm'
  refine ⟨cells X f hf, ⟨f, hf, ?_, at_cells f hf⟩, ?_⟩
  · intro z z' e
    funext i
    have hi : z ∈ t i ↔ z' ∈ t i := by
      constructor <;> rintro ⟨y, hy, h⟩
      · exact ⟨y, hy, r.iseqv.trans (r.iseqv.symm e) h⟩
      · exact ⟨y, hy, r.iseqv.trans e h⟩
    simp [f, hi]
  intro j
  by_cases hj : ∃ z, f z = j
  · obtain ⟨z, hz⟩ := hj
    obtain ⟨u, hu⟩ := hm.orbit r hr z
    refine ⟨u, fun i y hy hy' => ?_⟩
    have : z ∈ t i := by
      have hyi : y ∈ t i := ⟨y, subset_closure hy', r.iseqv.refl y⟩
      simpa [f, hyi] using congrFun (hz.trans (at_cells f hf _ _ hy).symm) i
    obtain ⟨w, hw, e⟩ := this
    exact hu i w e hw

  · obtain ⟨u, _⟩ := hm.orbit r hr 1
    exact ⟨u, fun i y hy => (hj ⟨_, at_cells f hf _ _ hy⟩).elim⟩

section
variable {D : Rack} {A : Alphabet} (x y z : D.Flag A)

private theorem sym : x.d1 y = y.d1 x := by
  simp only [Score.d1_eq_toReal, add_comm]

private theorem tri : x.d1 z ≤ x.d1 y + y.d1 z := by
  simp only [Score.d1_eq_integral]
  have i := Score.integrable_rdist_ge x.l2.l1 y.l2.l1
  have j := Score.integrable_rdist_ge y.l2.l1 z.l2.l1
  rw [← integral_add i j]
  exact integral_mono (Score.integrable_rdist_ge x.l2.l1 z.l2.l1)
    (i.add j) fun _ => rdist_triangle ..

private theorem cap {R : ℝ} (hR : 0 ≤ R) (hx : x.InRange (-R) R) (hy : y.InRange (-R) R) :
    x.d1 y ≤ 2 * R := by
  rw [Score.d1_eq_integral]
  calc
    _ ≤ ∫ t, (Ioc (-R) R).indicator (fun _ => (1:ℝ)) t := by
      apply integral_mono (Score.integrable_rdist_ge x.l2.l1 y.l2.l1)
      · exact integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const (by simp))
      intro t
      simp only
      by_cases ht : t ∈ Ioc (-R) R
      · rw [indicator_of_mem ht, rdist_eq]
        exact (sub_le_self _ (rk_nonneg _)).trans (D.rk_le_one _)

      rw [indicator_of_notMem ht]
      rcases le_or_gt t (-R) with ht' | ht'
      · have a := hx.1 t
        have b := hy.1 t
        rw [Score.ge_constant, ite_eq_left ht', top_le_iff] at a b
        rw [a, b, rdist_self]
      · have ht'' : ¬ t ≤ R := fun h => ht ⟨ht', h⟩
        have a := hx.2 t
        have b := hy.2 t
        rw [Score.ge_constant, ite_eq_right ht'', le_bot_iff] at a b
        rw [a, b, rdist_self]
    _ = 2 * R := by simp [integral_indicator measurableSet_Ioc, two_mul, hR]

end

variable {S : Static} {F : Surface K S} (hf : F.SlotLaw)
variable {A : Alphabet}

private def Reach (g : U → Equiv.Perm A) (ok : p.pane → U → Prop)
    (x y : (F.slot X).Flag A) (η : ℝ) : Prop :=
  ∀ (i : p.pane) (u : U), ok i u →
    ∀ (z : Shape K) (h : z.Mask (p.shape i)), z.side = X.side →
    let B := F.res (h.trans (p.partition.mask i))
    (B.flag (rename (g u) x)).d1 (B.flag y) ≤ η

include hf
variable {x x₀ y : (F.slot X).Flag A} {g : U → Equiv.Perm A} {η : ℝ}

private theorem local_error (hη : 0 ≤ η) (h : Reach g ok x₀ y η) (q : Pixel X)
    (j : q.pane) (u : U)
    (hu : ∀ i z, (q.shape j).thick z ≠ 0 → (p.shape i).thick z ≠ 0 → ok i u) :
    (rename (g u) ((q.proj F j).flag x₀)).d1 ((q.proj F j).flag y) ≤ η := by
  rw [← flag_rename]
  have m := q.partition.mask j
  let r := p.crop m.starts
  apply r.d1_le_of_proj hf hη
  intro i hi
  obtain ⟨z, hj, hi⟩ := p.crop_nonempty m.starts i hi
  unfold Tiles.Pixel.proj Surface.proj Surface.res
  rw [← Beam.flag_comp, ← Beam.flag_comp, ← hf.crop_trans]
  exact h i u (hu i z hj hi) _ (p.crop_mask m i) (q.partition.side j)


private theorem orbit_rotation (hd : d.Realizable) (hm : d.Mobile p ok)
    (hη : 0 ≤ η) (hx : x.d1 x₀ ≤ η) (h : Reach g ok x₀ y η)
    {r : Setoid K.Z} (hr : r ∈ d.walks) :
    ∃ (q : Pixel X) (e : q.pane → Equiv.Perm A), ByOrbit q r ∧ (q.rotate e x).d1 y ≤ 2 * η := by
  obtain ⟨q, hq, hq'⟩ := orbit_partition hd hm hr
  choose u hu using hq'
  let e (j : q.pane) := g (u j)
  refine ⟨q, e, hq, (tri _ (q.rotate e x₀) _).trans ?_⟩
  rw [q.d1_rotate hf, two_mul]
  refine add_le_add hx (q.d1_le_of_proj hf hη fun j _ => ?_)
  rw [q.proj_rotate hf]
  exact local_error hf hη h q j (u j) (hu j)

private theorem patch_rotation (hm : d.Mobile p ok)
    (q : Pixel X) (gap : q.pane)
    (ht : ∀ j ≠ gap, ∃ t ∈ d.patch, ∀ z, (q.shape j).thick z ≠ 0 → z ∈ t)
    {R : ℝ} (hR : 0 ≤ R) (hx₀ : x₀.InRange (-R) R) (hy : y.InRange (-R) R)
    (hη : 0 ≤ η) (hx : x.d1 x₀ ≤ η) (h : Reach g ok x₀ y η) :
    ∃ e : q.pane → Equiv.Perm A, e gap = 1 ∧
      (q.rotate e x).d1 y ≤ 2 * η + q.wt gap * (2*R) := by
  classical

  have hex (j : q.pane) :
      ∃ e : Equiv.Perm A, (j = gap → e = 1) ∧
        (rename e ((q.proj F j).flag x₀)).d1 ((q.proj F j).flag y)
          ≤ η + (if j = gap then 2 * R else 0) := by
    by_cases hj : j = gap
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [rename_one, ite_eq_left hj]
      exact (cap _ _ hR ((q.proj F j).flag_inRange hx₀) ((q.proj F j).flag_inRange hy)).trans
        (le_add_of_nonneg_left hη)
    · obtain ⟨t, ht', hh⟩ := ht j hj
      obtain ⟨u, hu⟩ := hm.patchwise t ht'
      refine ⟨g u, fun h' => (hj h').elim, ?_⟩
      rw [ite_eq_right hj, add_zero]
      exact local_error hf hη h q j u fun i z hz => hu i z (hh z hz)
  choose e he he' using hex
  refine ⟨e, he gap rfl, (tri _ (q.rotate e x₀) _).trans ?_⟩
  rw [q.d1_rotate hf, two_mul η, add_assoc, (q.split hf).d1_eq (q.rotate e x₀)]
  refine add_le_add hx (le_trans (b := ∑ j, q.wt j * (η + if j = gap then 2 * R else 0)) ?_ ?_)
  · simp_rw [q.proj_rotate hf]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he' j) (q.wt_nonneg _)
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact add_le_add (q.sum_le hf hη (fun _ _ => le_rfl)) le_rfl

/-- The zone criterion for leaf pricing. -/
theorem leaf {c : Tempo} {f : Frame c K} {pn : c.Plan} {w : f.Paint pn}
    {s : Side} {b : Band}
    (mc : 2 ≤ c.m) (hd : d.Realizable)
    (hp : d.Pays F (f.X s b) c.P c.m (b.cost s c.m))
    (hm : d.Mobile (f.pix s b) (fun i u => Rotates pn.n u (w.model s b i) (f.v s b i))) :
    w.Leaf F s b := by
  obtain ⟨q, gap, hg, ht, hh⟩ := hp
  intro R η hR hη A g x x₀ y hx hx₀ hy he hc
  obtain ⟨a, ha, ha'⟩ := patch_rotation hf hm q gap ht hR hx₀ hy hη he hc
  have hgap : q.wt gap * (2*R) ≤ R*exp (-c.P) := by
    have hz : 2 * q.wt gap ≤ exp (-c.P) := by linarith only [hg, exp_pos (-c.P)]
    rw [mul_comm 2 R, ← mul_assoc, mul_comm (q.wt gap) R, mul_assoc, mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hz hR
  refine ⟨q.rotate a x, q.rotate_inRange hf a x hx, ?_, hh R η hR hη x hx a ha ?_⟩
  · rw [sym]
    exact ha'.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast mc) hη) hgap)
  intro r hr
  obtain ⟨q', a', hq, he'⟩ := orbit_rotation hf hd hm hη he hc hr
  refine ⟨q', a', hq, (tri _ y _).trans ?_⟩
  rw [sym y]
  exact (add_le_add ha' he').trans (by linarith only [hgap])

end Zones
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
