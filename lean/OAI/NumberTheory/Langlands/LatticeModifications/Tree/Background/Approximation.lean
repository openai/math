module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Closed.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.ArithmeticGeometry.Langlands.Slot
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Probe.Angles

/-!
# From a generation ticket to approximation for trees
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory DG Shuttle PIT Supply Filter UpperHalfPlane

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

/-- One crate gives rank approximation, if its cells are good. -/
private theorem crate
    {A : Face} {B : Crate A}
    {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {X : D.Obj}
    {j : Enh (cpx (B.cells H v)) D}
    (h : B.Supplies P j 0 X)
    {p : D.triCat → Prop} (cl : Closed p) (cell : ∀ a, p (j.ob (cpx.single _ a))) :
    ∃ E Q : ℕ → D.Obj, (∀ i, p (E i)) ∧
      (∀ i, D.triCat.ext (E i) X (Q i)) ∧ P.RankNull atTop Q := by
  obtain ⟨S, _, -, d, f, h⟩ := h
  refine ⟨fun i => j.ob (S.ob i), fun i => D.triCat.coneObj (atV f i),
    fun i => ?_, fun i => D.triCat.coneObj_ext (atV f i), h.error⟩
  exact cl.complex j.exact (S.ob i) (fun k => ⟨neg_nonpos.mp ((d i).1 k), cell _⟩)

open Lab

private theorem cost_ray {F : Face} {R : F → ℚ} (h : ∀ i, 0 < R i)
    (s : ℕ → ℕ) (z : ℍ) (q : ℚ) :
    cost s ((z : ℂ) • rc (qr R)) (F.extend (q • R)) =
      (↑(∑ i : F, s i.val.1) : ℝ) * Slot.angle z q := by
  rw [cost, F.pack_extend, Nat.cast_sum, Finset.sum_mul, Probe.right]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  have h' : 0 < (R i : ℝ) := by exact_mod_cast h i
  change Probe.angle ((z : ℂ) * ((R i : ℝ) : ℂ)) ↑(q * R i) = _
  rw [mul_comm (z : ℂ), Rat.cast_mul, mul_comm (q : ℝ)]
  exact Probe.angle_scale _ h' _

private theorem payment {F : Face} {R : F → ℚ} (h : ∀ i, 0 < R i) (s : ℕ → ℕ)
    (z : ℍ) {x c : ℝ} (hc : x < c)
    (ha : (↑(∑ i : F, s i.val.1) : ℝ) * Slot.angle z x < 1/2) :
    ∃ (B : Crate F) (t : Col → ℚ) (y : ℝ), B.Core (-t) ∧
      -1 < -1/3 - cost s ((z : ℂ) • rc (qr R)) t ∧
      0 < y + c ∧ ∀ w, B.Core w → ∀ i : F, y * (R i : ℝ) ≤ (w i.val : ℝ) := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hq'
  have lt : q < r := by exact_mod_cast hr
  let t := F.extend (q • R)
  let lo := F.extend ((-r) • R)
  have l : ∀ k ∈ F, lo k < (-t) k := by
    intro k hk
    unfold lo t
    simp only [Pi.neg_apply, F.extend_apply, hk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, neg_mul]
    exact neg_lt_neg (mul_lt_mul_of_pos_right lt (h _))
  let B : Crate F := ⟨lo, fun k => (-t) k+1, fun k hk => (l k hk).trans (lt_add_one _)⟩
  refine ⟨B, t, -(r : ℝ), ⟨fun k hk => ?_, fun k hk => ⟨l k hk, lt_add_one _⟩⟩,
    ?_, by linarith only [hr'], ?_⟩
  · simp [t, F.extend_apply, hk]
  · rw [cost_ray h]
    have : Slot.angle z q ≤ Slot.angle z x := Probe.angle_antitone z.2 hq.le
    linarith only [(mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans_lt ha]
  · intro w hw i
    have e : lo i.val < w i.val := (hw.2 i.val i.property).1
    unfold lo at e
    rw [F.extend_val, Pi.smul_apply, smul_eq_mul] at e
    exact_mod_cast e.le

/-- Generation for a slot on a positive rational ray.
Approximate a high object by seed-generated objects (seeds of width
above −c in units of the ray), given small angle cost at x < c.
Here we may use as dimension bound the sum over the axes, even if
the ray's own degree is smaller. -/
theorem approximation_ray
    {G : Graph} {V : H.st.F.cone.Venue}
    {g : (H.grove.graph.box G).Rep V.C.Obj}
    {k : G.Obj} {s : ℕ → ℕ}
    (h : Souvenir H v V g k s)
    {R : H.st.F → ℚ} (r : ∀ i, 0 < R i)
    {z : ℍ} {x c : ℝ} (hc : x < c)
    (ha : (↑(∑ i : H.st.F, s i.val.1) : ℝ) * Slot.angle z x < 1/2)
    {X : V.C.Obj} (hX : (V.P.price ((z : ℂ) • rc (qr R))).High (-1/3) X)
    {p : V.C.triCat → Prop} (cl : Closed p)
    (seed : ∀ y : ℝ, 0 < y + c → ∀ a : Raw H v,
      (∀ i : H.st.F, y * (R i : ℝ) ≤ (a.grain.width i.val : ℝ)) →
      p ((engrave H v (g.row k)).ob (cpx.single _ a))) :
    ∃ E Q : ℕ → V.C.Obj, (∀ n, p (E n)) ∧
      (∀ n, V.C.triCat.ext (E n) X (Q n)) ∧
      (V.P.price ((z : ℂ) • rc (qr R))).RankNull atTop Q := by
  obtain ⟨B, t, y, ht, pay, hy, w⟩ := payment r s z hc ha
  let u := (z : ℂ) • rc (qr R)
  have hz : u ∈ H.st.F.cone.tube := by
    intro i
    change 0 < ((z : ℂ) * ((R i : ℝ) : ℂ)).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_pos z.2 (by exact_mod_cast r i)
  have sub : H.st.F ⊆ H.st.F := fun _ => id
  have e : V.P.Redeems (H.st.F.route H.st.F u) u := by
    rw [Supply.Face.route_self]
    exact .self hz
  have fac := h.face sub rfl hz e
  apply crate (fac.supplies B (-1/3) X 0 t hX ht (by simpa using pay)) cl
  intro a
  change p ((engrave H v (g.row k)).ob
    ((cpx.map (B.pour _ _ sub)).obj (cpx.single _ a)))
  rw [cpx.map_single]
  exact seed y hy _ (w _ (Crate.core_width a))

/-- Single-axis case, phrased with seeds given by graph vertices. -/
theorem approximation
    {G : Graph} {V : H.st.F.cone.Venue}
    {g : (H.grove.graph.box G).Rep V.C.Obj}
    {k : G.Obj} {s : ℕ → ℕ}
    (h : Souvenir H v V g k s)
    [Subsingleton H.st.F] (i : H.st.F)
    {z : ℍ} {x c : ℝ} (hc : x < c)
    (ha : s i.val.1 * Slot.angle z x < 1/2)
    {X : V.C.Obj} (hX : (V.P.price (fun _ => z)).High (-1/3) X)
    {p : V.C.triCat → Prop} (cl : Closed p)
    (seed : ∀ a : H.grove.V, 0 < (a.val.width i.val : ℝ) + c → p (g.obj (a, k))) :
    ∃ E Q : ℕ → V.C.Obj, (∀ n, p (E n)) ∧
      (∀ n, V.C.triCat.ext (E n) X (Q n)) ∧
      (V.P.price (fun _ => z)).RankNull atTop Q := by
  let R : H.st.F → ℚ := fun _ => 1
  have one : (fun _ => (z : ℂ)) = (z : ℂ) • rc (qr R) := by funext; simp [R]
  rw [one] at hX ⊢
  refine approximation_ray h (fun _ => one_pos) hc ?_ hX cl ?_
  · rwa [Finset.sum_eq_single i (fun j _ d => (d (Subsingleton.elim _ _)).elim) (by simp)]
  · intro y hy a wa
    exact cl.iso (Graph.Rep.isoAt h.read.some.symm (index a)) (seed (index a)
      (hy.trans_le (add_le_add_left (by simpa [R] using wa i) _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
