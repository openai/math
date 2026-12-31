module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Revolve

/-!
# The fee-moment transfer lemma

This file abstracts the calculation so it can be used for both
the ordinary price and the sector price in a weighted-projective
extension. A finite family of rows carries:

* two vertical readings `u` (bare clip) and `d` (marked clip), with
  intended values 0 ≤ d ≤ u ≤ t;
* a linear cost form (integration at each row) on a polynomial ring;
* horizontal variables, bare and marked line classes, and an
  extra vertical variable.

One identity of monic tests gives the transfer rule at the leading
power by integration by parts. All higher powers follow from a second
monic relation; these model the normal-bundle recurrence in
`dep:push` in the manuscript. No direct identification of a joint
exceptional component is needed here. The recurrence applies even
with the extra variable because of its own monic relation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type}

structure Roll (ι : Type) (I : Type*) (R : Type*) [CommRing R] [Algebra ℝ R] where
  X : ι → R
  U : R
  V : R
  W : R
  u : I → ℝ
  d : I → ℝ
  cost : I → R →ₗ[ℝ] ℝ

namespace Roll

variable {I R : Type*} [CommRing R] [Algebra ℝ R] (c : Roll ι I R)

abbrev bare := readout c.X c.U
abbrev mark := readout c.X c.V

variable [Fintype I]

/-- Integration against the rows, with scalar weights. -/
def total (f : I → ℝ) : R →ₗ[ℝ] ℝ :=
  ∑ i, f i • c.cost i

lemma total_apply (f) (x) : c.total f x = ∑ i, f i * c.cost i x := by
  simp [total]

lemma total_zero {f} {x} (h : ∀ i, f i ≠ 0 → c.cost i x = 0) : c.total f x = 0 := by
  rw [total_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : f i = 0
  · rw [hi, zero_mul]
  · rw [h _ hi, mul_zero]

/-- The marked and bare monic relations, the binary-row relations,
vanishing by horizontal dimension, and the monic extra-variable relation.
All vanishing assertions here are against any residual polynomial. -/
structure Bridge (t : ℝ) (m e : ℕ) (A B : Plane ι) : Prop where
  upright : Upright m (A * B)
  swap (y) : c.total c.u (c.V * y) = c.total c.d (c.U * y)
  raw (i) : c.d i ≠ 0 → ∀ y, c.cost i (c.U * c.bare A * y) = 0
  gap (i) : c.d i ≠ 0 → ∀ y, c.cost i ((c.V - c.U) * c.mark B * y) = 0
  outer (i) : c.d i ≠ 0 → c.u i ≠ t → ∀ y, c.cost i (c.bare A * y) = 0
  inner (i) : c.u i ≠ c.d i → ∀ y, c.cost i (c.mark B * y) = 0
  high (i) : c.d i ≠ 0 → ∀ (ls : List ι), ls.length = m + 1 →
    ∀ y, c.cost i ((ls.map c.X).prod * y) = 0
  canopy : ∃ q : Plane ι, Upright (e + 1) q ∧ ∀ i, c.d i ≠ 0 →
    ∀ y, c.cost i (readout c.X c.W q * y) = 0

namespace Bridge

variable {c} {t m e A B} (h : c.Bridge t m e A B)
include h

private lemma change_A {i} (hd : c.d i ≠ 0) (y) :
    c.cost i (c.mark A * c.mark B * y) = c.cost i (c.bare A * c.mark B * y) := by
  obtain ⟨z, hz⟩ : c.V - c.U ∣ c.mark A - c.bare A := dv_readout ..
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← sub_mul, hz, mul_right_comm _ z,
    mul_assoc _ z]
  exact h.gap _ hd _

private lemma vanish {i} (hd : c.d i ≠ 0) (y) :
    c.cost i (c.mark (A * B) * (c.V * y)) = 0 := by
  rw [map_mul c.mark, h.change_A hd]
  have eq (u v a b : R) :
      a * b * (v * y) = (v - u) * b * (a * y) + u * a * (b * y) := by ring
  rw [eq c.U, map_add, h.gap _ hd, h.raw _ hd, add_zero]

private lemma binary {i} (hd : c.d i ≠ 0) (ht : c.d i ≠ t) (y) :
    c.cost i (c.mark (A * B) * y) = 0 := by
  rw [map_mul c.mark, h.change_A hd]
  by_cases hi : c.u i = c.d i
  · rw [mul_assoc]
    exact h.outer _ hd (hi ▸ ht) _
  · rw [mul_comm _ (c.mark B), mul_assoc]
    exact h.inner _ hi _

/-- Transfer on the product monic itself; arbitrary residual variable `y`. -/
private lemma anchor (y) :
    c.total c.d (c.mark (A * B) * y) =
      c.total c.u (c.bare (A * readout hor 0 B) * y) := by
  rw [map_mul c.mark, map_mul c.bare]
  trans c.total c.u (c.bare A * c.mark B * y)
  · rw [total_apply, total_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans c.d i * c.cost i (c.bare A * c.mark B * y)
    · by_cases hd : c.d i = 0
      · rw [hd, zero_mul, zero_mul]
      · rw [h.change_A hd]
    by_cases hi : c.u i = c.d i
    · rw [hi]
    · rw [mul_comm _ (c.mark B), mul_assoc, h.inner _ hi, mul_zero, mul_zero]
  · have d : c.V ∣ c.mark B - c.bare (readout hor 0 B) := by
      simpa [bare, mark] using dv_readout c.X c.V 0 B
    obtain ⟨z, hz⟩ := d
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, hz,
      mul_left_comm _ c.V, mul_assoc, h.swap, mul_assoc (c.bare A), ← mul_assoc c.U]
    exact c.total_zero fun _ hd => h.raw _ hd _

private lemma weighted (ψ : ℝ → ℝ) (s : ℝ) (h0 : ψ 0 = 0) (ht : ψ t = s * t) (y) :
    c.total (ψ ∘ c.d) (c.mark (A * B) * y) =
      s * c.total c.u (c.bare (A * readout hor 0 B) * y) := by
  rw [← h.anchor, total_apply, total_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc]
  by_cases hd : c.d i = 0
  · rw [hd, h0, mul_zero]
  by_cases h' : c.d i = t
  · rw [h', ht]
  rw [h.binary hd h', mul_zero, mul_zero]

private lemma tall {i} (hd : c.d i ≠ 0) {ls : List ι} (hlen : m < ls.length) (y) :
    c.cost i ((ls.map c.X).prod * y) = 0 := by
  rw [← List.take_append_drop (m + 1) ls, List.map_append, List.prod_append, mul_assoc]
  exact h.high _ hd _ (by rw [List.length_take, min_eq_left hlen]) _

private lemma thin {i} (hd : c.d i ≠ 0) (y) {n} (hn : m + e < n)
    {p} (hp : IsHomogeneous p n) :
    c.cost i (readout c.X c.W p * y) = 0 := by
  obtain ⟨q, hq, v⟩ := h.canopy
  refine hq.induction hp ?_ ?_ ?_ ?_ ?_
  · simp
  · intro p r hp hr; rw [map_add (readout c.X c.W), add_mul, map_add, hp, hr, add_zero]
  · intro s p hp
    rw [map_smul (readout c.X c.W), smul_mul_assoc, map_smul, hp, smul_zero]
  · intro j ls hj len
    rw [mul_comm (ver ^ j), map_mul (readout c.X c.W), mul_assoc]
    simp only [map_list_prod, List.map_map, Function.comp_def, readout_hor]
    exact h.tall hd (by omega) _
  · intro j ls _
    rw [map_mul (readout c.X c.W), mul_assoc]
    exact v _ hd _

private lemma low {i} (hd : c.d i ≠ 0) {j k} {ls : List ι} (hj : j < m)
    (hlen : j + ls.length + k = 2 * m + e) :
    c.cost i (c.mark (ver ^ j * (ls.map hor).prod) * c.W ^ k) = 0 := by
  have hp : IsHomogeneous (place (ls.map MvPolynomial.X).prod * ver ^ k)
      (ls.length + k) :=
    (homogeneous_place (homogeneous_list_X ls)).mul
      (by simpa using (homogeneous_ver (ι := ι)).pow k)
  have g := h.thin hd (c.V ^ j) (by omega) hp
  rw [map_mul (readout c.X c.W), readout_place, map_pow (readout c.X c.W),
    readout_ver, mul_comm _ (c.V ^ j), ← mul_assoc] at g
  simpa [mark, ← place_list_X] using g

/-- Moment transfer. Arbitrary test weight through the clip reading can
be applied on the marked side; it acts by a scalar, because intermediate
reading rows contribute zero. -/
theorem transfer (ψ : ℝ → ℝ) (s : ℝ) (h0 : ψ 0 = 0) (ht : ψ t = s * t)
    {n k} (hlen : n + k = 2 * m + e) {p} (hp : IsHomogeneous p n) :
    c.total (ψ ∘ c.d) (c.mark p * c.W ^ k) =
      s * c.total c.u (c.bare (revolve m A B p) * c.W ^ k) := by
  have ne {i} (hi : (ψ ∘ c.d) i ≠ 0) : c.d i ≠ 0 :=
    fun h => hi (by rw [Function.comp_apply, h, h0])
  refine h.upright.induction hp ?_ ?_ ?_ ?_ ?_
  · simp
  · intro p r hp hr
    simp [add_mul, hp, hr, mul_add]
  · intro a p hp
    rw [map_smul c.mark, smul_mul_assoc, map_smul, hp, map_smul (revolve m A B),
      map_smul c.bare, smul_mul_assoc, map_smul]
    simp only [smul_eq_mul]; ring
  · intro j ls hj len
    rw [c.total_zero (fun i hi => h.low (ne hi) hj (by omega))]
    rw [← place_list_X, revolve_place, revolve_small h.upright _ hj]
    · simp
    simpa using (homogeneous_ver (ι := ι)).pow j
  · intro j ls _
    cases j with
    | zero =>
      rw [pow_zero, one_mul, ← place_list_X, revolve_place, revolve_root h.upright,
        map_mul c.mark, mul_assoc, h.weighted ψ s h0 ht, map_mul c.bare, mul_assoc]
      simp [bare, mark, -place_list_X, mul_assoc]
    | succ j =>
      rw [pow_succ', mul_assoc ver, ← mul_assoc (A * B), revolve_zero h.upright,
        mul_assoc (A * B), map_mul c.mark, map_mul c.mark ver]
      have : c.mark ver = c.V := readout_ver ..
      rw [this, mul_assoc, mul_assoc, map_zero, zero_mul, map_zero, mul_zero]
      exact c.total_zero fun i hi => h.vanish (ne hi) _

end Bridge
end Roll
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
