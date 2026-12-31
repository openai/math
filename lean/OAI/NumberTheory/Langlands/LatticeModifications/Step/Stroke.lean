module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Gauss

import Mathlib.Tactic.Group

/-!
# Upper-cell coordinates in a box, for a single step

Fix an input frame. The output lattice of the corresponding upper-cell
variation, viewed modulo some ideal of the frame ring, determines the
coordinate precisely modulo the sum of the tag ideal and the induced
ideal on the base. Moreover if we have any exact modification which
reduces to one of these, it is also in the upper cell (provided the
induced ideal is Jacobson). We can lift the given coordinate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
variable (s : Step n E)

local notation "ι" => algebraMap A R
local notation "G" => Gauge.map (algebraMap A R)

/-- Output frame at a cell variation of a diagonal step. -/
def stroke (z : Rˣ) (x : Gauge n E R) (u : s.UpperIdx → A) : Gauge n E R :=
  x * G (s.upper u) * s.diag z

variable {t : A} {z : Rˣ} {x y : Gauge n E R} {u v : s.UpperIdx → A} {I : Ideal R}

lemma congr_upper (J : Ideal A) (h : ∀ i, u i - v i ∈ J) :
    Gauge.Congr J (s.upper u) (s.upper v) := by
  rw [Gauge.Congr, s.map_upper, s.map_upper]
  exact congrArg _ (funext fun i => Ideal.Quotient.eq.mpr (h i))

lemma congr_stroke (h : Gauge.Congr I x y) (hc : ∀ i, u i - v i ∈ I.comap ι) :
    Gauge.Congr I (s.stroke z x u) (s.stroke z y v) :=
  (h.mul ((Gauge.congr_map _).mpr (s.congr_upper _ hc))).mul (.refl ..)

section
variable (hz : algebraMap A R t = z.val)
include hz

lemma diag_edge (a : s.Edge t) :
    G (Edge.src a) * s.diag z = s.diag z * G (Edge.dst a) := by
  rw [← across_iff_diag, Gauge.matrix_map, Gauge.matrix_map, ← hz]
  exact a.across.map ι

lemma mk_mul_edge (a : s.Edge t) (x : Gauge n E R) :
    Coset.mk A (x * G (Edge.src a) * s.diag z) = Coset.mk A (x * s.diag z) := by
  rw [mul_assoc, diag_edge s hz, ← mul_assoc, Coset.mk_mul_map]

/-- If outputs agree, the input change is the source of a divided edge
on the quotient integral ring. -/
lemma edge_of_close {a : Gauge n E A}
    (h : Coset.Close I (Coset.mk A (x * s.diag z)) (Coset.mk A (x * G a * s.diag z))) :
    ∃ b : s.Edge (Ideal.Quotient.mk (I.comap ι) t),
      Edge.src b = Gauge.map (Ideal.Quotient.mk (I.comap ι)) a := by
  let q := Ideal.Quotient.mk (I.comap ι)
  let j := Ideal.quotientMap I ι le_rfl
  let r := Ideal.Quotient.mk I
  let z' := Units.map r.toMonoidHom z
  have hq (g : Gauge n E A) : Gauge.map j (Gauge.map q g) = Gauge.map r (G g) := rfl
  have ht : j (q t) = z'.val := congrArg r hz
  obtain ⟨b,hb⟩ := Coset.close_mk.mp h
  refine ⟨Edge.mk (Gauge.map q a) (Gauge.map q b) ?_, rfl⟩
  refine (across_iff_diag_map (f := j) Ideal.quotientMap_injective ht).mpr ?_
  rw [hq, hq, ← s.map_diag]
  exact mul_left_cancel (a := Gauge.map r x) (by
    simpa only [map_mul, mul_assoc] using (Eq.symm hb))

lemma mk_stroke_eq_of_dvd (h : ∀ i, t ∣ u i - v i) :
    Coset.mk A (s.stroke z x u) = Coset.mk A (s.stroke z x v) := by
  obtain ⟨a,e⟩ : ∃ a : s.Edge t, Edge.src a = s.upper (u-v) :=
    Edge.exists_src_iff _ |>.mpr (fun i => by rw [upper_entry]; exact h i)
  unfold stroke
  rw [← s.mk_mul_edge hz a (x*G (s.upper v)), e, mul_assoc x (G (s.upper v)) (G _), ← map_mul,
    ← upper_add, add_sub_cancel]

lemma close_stroke_iff (h : Gauge.Congr I x y) :
    Coset.Close I (Coset.mk A (s.stroke z x u)) (Coset.mk A (s.stroke z y v)) ↔
      ∀ i, u i - v i ∈ I.comap ι ⊔ Ideal.span {t} := by
  let q := Ideal.Quotient.mk (I.comap ι)
  constructor
  · intro hc i
    have h' : Coset.Close I (Coset.mk A (s.stroke z x v)) (Coset.mk A (s.stroke z x u)) :=
      (Coset.close_mk_of_congr (s.congr_stroke h (by simp))).trans hc.symm
    have hs := s.edge_of_close hz (I := I) (x := x * G (s.upper v))
      (a := s.upper (u-v)) (by
        rw [mul_assoc x _ (G _), ← map_mul, ← s.upper_add, add_sub_cancel]
        exact h')
    have d := (Edge.exists_src_iff _).mp hs i
    rw [s.map_upper, s.upper_entry] at d
    obtain ⟨c, e⟩ := d
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Submodule.mem_sup.mpr
      ⟨_, Ideal.Quotient.eq.mp (show q (u i - v i) = q (t*a) by rw [map_mul]; exact e),
        t*a, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), sub_add_cancel ..⟩
  · intro hc
    choose a ha b hb he using (fun i => Submodule.mem_sup.mp (hc i))
    let w := fun i => u i - a i
    rw [← s.mk_stroke_eq_of_dvd hz (u := w) (v := v)]
    · exact Coset.close_mk_of_congr (s.congr_stroke h
        (fun i => by simpa [w] using ha i))
    · intro i
      dsimp only [w]
      rw [sub_right_comm, ← he, add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mp (hb i)

/-- Choose a near-adapted change. -/
lemma exists_adapt_close
    (jac : IsLocalHom (Ideal.Quotient.mk (I.comap ι)))
    {M : Coset n E A R}
    (h : s.Modifies z (Coset.mk A x) M)
    (hc : Coset.Close I (Coset.mk A (x * s.diag z)) M) :
    ∃ a : Gauge n E A, Gauge.Congr (I.comap ι) a 1 ∧
      Coset.mk A (x * G a * s.diag z) = M := by
  obtain ⟨a,rfl⟩ := (s.modifies_mk ..).mp h
  obtain ⟨b, e⟩ := s.edge_of_close hz hc
  obtain ⟨c,rfl⟩ := Edge.map_surjective (Ideal.Quotient.mk_surjective) jac (t := t) rfl b
  refine ⟨a * Edge.src c⁻¹, ?_, ?_⟩
  · rw [Edge.src_map] at e
    rw [Gauge.Congr, map_mul, map_inv, map_inv, e, map_one, mul_inv_cancel]
  · rw [map_mul, ← mul_assoc, s.mk_mul_edge hz]
end

lemma pivot_congr_one {J : Ideal A} (jac : IsLocalHom (Ideal.Quotient.mk J))
    {a : Gauge n E A} (ha : Gauge.Congr J a 1) : s.Pivot a := by
  rw [← s.pivot_map_iff jac, ha, map_one]
  exact s.pivot_one

lemma gauss_congr {J : Ideal A} {a b : Gauge n E A}
    (ha : s.Pivot a) (hb : s.Pivot b) (h : Gauge.Congr J a b) :
    ∀ i, s.gauss a i - s.gauss b i ∈ J := by
  have e := congrArg s.gauss h
  rw [s.gauss_map _ ha, s.gauss_map _ hb] at e
  exact fun i => Ideal.Quotient.eq.mp (congrFun e i)

lemma gauss_mem {J : Ideal A} {a : Gauge n E A}
    (ha : s.Pivot a) (h : Gauge.Congr J a 1) :
    ∀ i, s.gauss a i ∈ J := by
  simpa only [s.gauss_one, Pi.zero_apply, sub_zero]
    using s.gauss_congr ha s.pivot_one h

lemma stroke_gauss (hz : ι t = z.val) {a : Gauge n E A} (ha : s.Pivot a)
    (x : Gauge n E R) :
    Coset.mk A (s.stroke z x (s.gauss a)) =
      Coset.mk A (x * G a * s.diag z) := by
  obtain ⟨b,e⟩ := s.exists_edge_of_mem_lower t (s.gauss_spec ha)
  unfold stroke
  rw [← s.mk_mul_edge hz b, e, mul_assoc x, ← map_mul, mul_inv_cancel_left]

/-- Lift a cell coordinate from the quotient to the given modification;
one can do this for all nearby frames of the input lattice, compatibly
with deeper congruences. -/
lemma exists_stroke (hz : ι t = z.val)
    (jac : IsLocalHom (Ideal.Quotient.mk (I.comap ι)))
    {L M : Coset n E A R}
    (h : s.Modifies z L M)
    (hL : Coset.Close I (Coset.mk A x) L)
    (hM : Coset.Close I (Coset.mk A (s.stroke z x u)) M) :
    ∃ f : Gauge n E R → s.UpperIdx → A,
      (∀ y, Coset.mk A y = L → Gauge.Congr I x y →
        (∀ i, f y i - u i ∈ I.comap ι) ∧ Coset.mk A (s.stroke z y (f y)) = M) ∧
      (∀ y w, Coset.mk A y = L → Gauge.Congr I x y →
        Coset.mk A w = L → Gauge.Congr I x w →
        ∀ J, Gauge.Congr J y w → ∀ i, f y i - f w i ∈ J.comap ι) := by
  obtain ⟨x',e,hx⟩ := hL.frame
  let U := G (s.upper u)
  have e' : Coset.mk A (x' * U) = L := (Coset.mk_mul_map ..).trans e
  obtain ⟨a,ha,out⟩ := s.exists_adapt_close hz jac (x := x' * U)
    (by rw [e']; exact h)
    ((Coset.close_mk_of_congr ((hx.symm.mul (.refl I U)).mul (.refl I _))).trans hM)
  have eb (y : Gauge n E R) (ey : Coset.mk A y = L) :
      ∃ b, G b = (y * U)⁻¹ * (x' * U) * G a := by
    obtain ⟨c,hc⟩ := Coset.mk_eq_mk.mp (show Coset.mk A (y * U) = Coset.mk A (x' * U)
      from ((Coset.mk_mul_map ..).trans ey).trans e'.symm)
    refine ⟨c*a, ?_⟩
    rw [map_mul, ← hc, inv_mul_cancel_left]
  choose! b hb using eb
  have bc (y : Gauge n E R) (ey : Coset.mk A y = L) (cy : Gauge.Congr I x y) :
      Gauge.Congr (I.comap ι) (b y) 1 := by
    rw [← Gauge.congr_map, hb y ey, map_one]
    simpa using ((((cy.symm.trans hx).mul (.refl I U)).inv.mul
      (.refl I (x'*U))).mul ((Gauge.congr_map _).mpr ha))
  refine ⟨fun y => u + s.gauss (b y), ?_, ?_⟩
  · intro y ey cy
    have p := s.pivot_congr_one jac (bc y ey cy)
    refine ⟨?_, ?_⟩
    · simpa using s.gauss_mem p (bc y ey cy)
    · have e₂ := s.stroke_gauss hz p (y * U)
      rw [hb y ey, ← mul_assoc (y*U), mul_inv_cancel_left, out] at e₂
      rw [stroke, s.upper_add, map_mul, ← mul_assoc]
      exact e₂
  · intro y w ey cy ew cw J c
    simp only [Pi.add_apply, add_sub_add_left_eq_sub]
    apply s.gauss_congr (s.pivot_congr_one jac (bc y ey cy)) (s.pivot_congr_one jac (bc w ew cw))
    rw [← Gauge.congr_map, hb y ey, hb w ew]
    exact (((c.mul (by rfl)).inv.mul (by rfl)).mul (by rfl))

end OAI.NumberTheory.Langlands.LatticeModifications.Step
