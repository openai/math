module

public import OAI.NumberTheory.ABC.Witt.Basic
public import OAI.NumberTheory.ABC.Witt.Weight
import OAI.NumberTheory.Vojta.Geometry.WittDifferential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Lightweight real-indexed ring filtration, cf. `IsRingFiltration`.
`F.has d x`: x has degree at most d. -/
structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)

lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx

lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h

lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)

lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)

lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd

/-- Polynomial extension by a weight. No signs required. -/
def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)

lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero

lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero

/-! ## Witt extension -/

section
open AddMonoidAlgebra

private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero

private def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))

variable {p s : ℕ} [Fact p.Prime]

private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm

end

/-- An admissible sequence of extra allowances. -/
structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)

lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)

variable {p s : ℕ} [Fact p.Prime]

open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)


private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i

variable [CharP R p]

/-- A Witt extension of a filtration with extra allowance `a_j` in slot j
(measured in units `p ^ j`). -/
def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
