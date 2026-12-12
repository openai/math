module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Hensel

/-!
# Elementary interpolation on a plane curve

We prepare a zero-cycle argument for the curve step.

* `Plane k`: curve given by a polynomial `F ∈ k[X][Y]`, monic in `Y`
  of degree `d`.
* `Fiber`: a vertical fiber split with `d` distinct points.
* `Batch`: a finite family of such fibers at distinct values of `X`,
  i.e., a cut by the squarefree monic vanishing polynomial `A(X)`,
  say of degree `N`.
* We consider perturbing `A` by `r(X,Y)` from a box of monomials
  (degree in `Y` below `d`, in `X` below `N` minus an overhead
  depending only on `F`).
* `Batch.exists_unique`: For any such perturbation over an
  algebraically closed extension, specializing to zero via a place,
  the points of the resulting cut on the curve specialize bijectively
  to the original fibers.

The last fact uses a bound of `d N` distinct points (polynomial
reduction) together with lifting the `d N` simple points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Polynomial

structure Plane (k : Type) [Field k] where
  poly : k[X][X]
  monic : poly.Monic
  positive : 0 < poly.natDegree

namespace Plane

abbrev Pair (R : Type) := Fin 2 → R

theorem pair_ext {R} {x y : Pair R} (h : x 0 = y 0) (h' : x 1 = y 1) : x = y := by
  funext i
  fin_cases i <;> assumption

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [CommRing S]

variable (F : Plane k)

def d := F.poly.natDegree

/-- Weight assigned to `Y` (weight one for `X`). -/
def wt := ((Finset.range F.d).sup fun i => (F.poly.coeff i).natDegree) + 1

theorem coeff_lt_wt {i : ℕ} (hi : i < F.d) :
    (F.poly.coeff i).natDegree < F.wt :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (F.poly.coeff i).natDegree)
    (Finset.mem_range.mpr hi))

/-- How much lower in degree in `X` we require the perturbation to be. -/
def gap : ℕ := F.d * F.wt

def eval (f : k →+* R) (x : Pair R) : R :=
  F.poly.eval₂ (eval₂RingHom f (x 0)) (x 1)

theorem map_eval (f : k →+* R) (g : R →+* S) (x : Pair R) :
    g (F.eval f x) = F.eval (g.comp f) (g ∘ x) := by
  unfold eval
  rw [hom_eval₂]
  congr 1
  ext <;> simp

abbrev Box (m : ℕ) := Fin F.d × Fin m

def pert {m : ℕ} (r : F.Box m → R) (x : Pair R) : R :=
  ∑ j, ∑ i, r (j,i) * x 0 ^ i.val * x 1 ^ j.val

@[simp] theorem pert_zero {m : ℕ} (x : Pair R) : F.pert (m := m) 0 x = 0 := by simp [pert]

theorem map_pert (g : R →+* S) {m : ℕ} (r : F.Box m → R) (x : Pair R) :
    g (F.pert r x) = F.pert (g ∘ r) (g ∘ x) := by simp [pert]

structure Fiber where
  a : k
  root : Fin F.d → k
  inj : Function.Injective root
  split : F.poly.map (evalRingHom a) = ∏ i, (X - C (root i))

structure Batch (ι : Type) where
  fiber : ι → F.Fiber
  inj : Function.Injective fun i => (fiber i).a

variable {F}

theorem eval_fiber (D : F.Fiber) (f : k →+* R) (x : Pair R) (h : x 0 = f D.a) :
    F.eval f x = ∏ i, (x 1 - f (D.root i)) := by
  have e : eval₂RingHom f (x 0) = f.comp (evalRingHom D.a) := by ext <;> simp [h]
  rw [eval, e, ← eval_map, ← map_map, D.split, eval_map]
  change eval₂RingHom f (x 1) _ = _
  rw [map_prod]
  simp

def Fiber.point (D : F.Fiber) (j : Fin F.d) : Pair k := ![D.a, D.root j]

@[simp] theorem Fiber.point_zero (D : F.Fiber) (j : Fin F.d) : D.point j 0 = D.a := rfl

@[simp] theorem Fiber.point_one (D : F.Fiber) (j : Fin F.d) :
    D.point j 1 = D.root j := rfl

theorem Fiber.eval_point (D : F.Fiber) (j : Fin F.d) :
    F.eval (.id k) (D.point j) = 0 := by
  rw [eval_fiber D _ _ rfl]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)

namespace Batch

variable {ι : Type} (D : F.Batch ι)

def point (ij : ι × Fin F.d) : Pair k := (D.fiber ij.1).point ij.2

theorem point_injective : Function.Injective D.point := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  obtain rfl : i = j := D.inj (congrFun e 0)
  obtain rfl : s = t := (D.fiber i).inj (congrFun e 1)
  rfl

variable [Fintype ι]

def prodPoly : k[X] := ∏ i, (X - C (D.fiber i).a)

theorem monic : D.prodPoly.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree : D.prodPoly.natDegree = Fintype.card ι := by
  unfold prodPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem eval_prodPoly (f : k →+* R) (x : R) :
    D.prodPoly.eval₂ f x = ∏ i, (x - f (D.fiber i).a) := by
  unfold prodPoly
  change eval₂RingHom f x _ = _
  rw [map_prod]
  simp

variable {m : ℕ}

def cut (f : k →+* R) (r : F.Box m → R) (x : Pair R) : R :=
  D.prodPoly.eval₂ f (x 0) + F.pert r x

def Solution (f : k →+* R) (r : F.Box m → R) (x : Pair R) : Prop :=
  F.eval f x = 0 ∧ D.cut f r x = 0

theorem map_cut (f : k →+* R) (g : R →+* S) (r : F.Box m → R) (x : Pair R) :
    g (D.cut f r x) = D.cut (g.comp f) (g ∘ r) (g ∘ x) := by
  rw [cut, cut, map_add, hom_eval₂, map_pert]
  rfl

theorem solution_point (m) (ij : ι × Fin F.d) :
    D.Solution (m := m) (.id k) 0 (D.point ij) := by
  refine ⟨(D.fiber ij.1).eval_point _, ?_⟩
  rw [cut, pert_zero, add_zero, eval_prodPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ ij.1) (sub_self _)

end Batch

/-! ### The bound by polynomial reduction -/

private theorem curve_relation {f : k →+* R} {x : Pair R} (h : F.eval f x = 0) :
    x 1 ^ F.d = -∑ j ∈ Finset.range F.d, ∑ i ∈ Finset.range ((F.poly.coeff j).natDegree + 1),
      f ((F.poly.coeff j).coeff i) * x 0 ^ i * x 1 ^ j := by
  rw [eval, eval₂_eq_sum_range, Finset.sum_range_succ, F.monic.coeff_natDegree,
    map_one, one_mul, add_comm] at h
  rw [eq_neg_iff_add_eq_zero]
  simp only [← Finset.sum_mul, ← eval₂_eq_sum_range]
  exact h

namespace Batch

variable {ι : Type} [Fintype ι] (D : F.Batch ι) {m : ℕ}

private theorem cut_relation {f : k →+* R} {x : Pair R} {r : F.Box m → R}
    (h : D.cut f r x = 0) :
    x 0 ^ Fintype.card ι =
      -((∑ i ∈ Finset.range (Fintype.card ι), f (D.prodPoly.coeff i) * x 0 ^ i) + F.pert r x) := by
  rw [cut, eval₂_eq_sum_range, Finset.sum_range_succ, D.monic.coeff_natDegree,
    map_one, one_mul, D.natDegree] at h
  rw [eq_neg_iff_add_eq_zero, ← add_assoc]
  rwa [add_comm _ (∑ _ ∈ _, _)]

private theorem reduction [Algebra R S] (hm : m + F.gap ≤ Fintype.card ι)
    (f : k →+* R) (r : F.Box m → R) (x : Pair S)
    (hx : D.Solution ((algebraMap R S).comp f) (algebraMap R S ∘ r) x)
    (M : Submodule R S)
    (hM : ∀ i < Fintype.card ι, ∀ j < F.d, x 0 ^ i * x 1 ^ j ∈ M)
    (a b : ℕ) : x 0 ^ a * x 1 ^ b ∈ M := by
  induction h : a + b * F.wt using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have step (A B i j : ℕ) (c : R)
        (h' : A + i + (B + j) * F.wt < n) :
        x 0 ^ A * x 1 ^ B * (algebraMap R S c * x 0 ^ i * x 1 ^ j) ∈ M := by
      have e := M.smul_mem c (ih _ h' (A+i) (B+j) rfl)
      rw [Algebra.smul_def, pow_add, pow_add] at e
      convert e using 1
      ac_rfl
    rcases le_or_gt F.d b with hb|hb
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [add_comm F.d, pow_add, ← mul_assoc, curve_relation hx.1, mul_neg]
      simp only [Finset.mul_sum]
      refine M.neg_mem (M.sum_mem fun j hj => M.sum_mem fun i hi => step _ _ _ _ _ ?_)
      rw [Finset.mem_range] at hi hj
      have := F.coeff_lt_wt hj
      have hh := Nat.mul_le_mul_right F.wt (show j + 1 ≤ F.d from hj)
      rw [add_mul, one_mul] at hh
      rw [← h, add_mul, add_mul]
      omega
    rcases lt_or_ge a (Fintype.card ι) with ha|ha
    · exact hM a ha b hb
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, mul_assoc, mul_comm (_ ^ Fintype.card ι), D.cut_relation hx.2,
      mul_neg, mul_add, Finset.mul_sum]
    apply M.neg_mem
    apply M.add_mem
    · apply M.sum_mem
      intro i hi
      rw [Finset.mem_range] at hi
      have e := step a b i 0 (f (D.prodPoly.coeff i)) (by rw [add_zero]; omega)
      rw [pow_zero, mul_one] at e
      exact e
    · simp only [pert, Finset.mul_sum]
      refine M.sum_mem fun j _ => M.sum_mem fun i _ => step _ _ _ _ _ ?_
      have := Nat.mul_le_mul_right F.wt j.isLt.le
      rw [gap] at hm
      rw [add_mul]
      omega

variable {L : Type} [Field L]

private def character (x : Pair L) : Multiplicative (ℕ × ℕ) →* L where
  toFun q := x 0 ^ q.toAdd.1 * x 1 ^ q.toAdd.2
  map_one' := by simp
  map_mul' _ _ := by simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]; ac_rfl

private theorem character_injective : Function.Injective (character (L := L)) := by
  intro x y e
  exact pair_ext (by simpa [character] using DFunLike.congr_fun e (.ofAdd (1,0)))
    (by simpa [character] using DFunLike.congr_fun e (.ofAdd (0,1)))

theorem linearIndependent (hm : m + F.gap ≤ Fintype.card ι)
    (f : k →+* L) (r : F.Box m → L) {I : Type} {x : I → Pair L}
    (hx : ∀ i, D.Solution f r (x i)) (hi : Function.Injective x) :
    LinearIndependent L (fun i (s : F.Box (Fintype.card ι)) =>
      x i 0 ^ s.2.val * x i 1 ^ s.1.val) := by
  let v : Pair (I → L) := fun j i => x i j
  let a := algebraMap L (I → L)
  let ev := Pi.evalRingHom (fun _ : I => L)
  have hv : D.Solution (a.comp f) (a ∘ r) v :=
    ⟨funext fun i => (F.map_eval _ (ev i) v).trans (hx i).1,
      funext fun i => (D.map_cut _ (ev i) _ v).trans (hx i).2⟩
  rw [linearIndependent_iff']
  intro s g hg
  let ell : (I → L) →ₗ[L] L := ∑ i ∈ s, g i • LinearMap.proj i
  have hrow (l j : ℕ) :
      v 0 ^ l * v 1 ^ j ∈ LinearMap.ker ell ↔
        ∑ i ∈ s, g i * (x i 0 ^ l * x i 1 ^ j) = 0 := by
    simp [ell, v, smul_eq_mul]
  have hbase (l : ℕ) (hl : l < Fintype.card ι) (j : ℕ) (hj : j < F.d) :
      v 0 ^ l * v 1 ^ j ∈ LinearMap.ker ell := by
    rw [hrow]
    simpa [smul_eq_mul] using congrFun hg (⟨j,hj⟩, ⟨l,hl⟩)
  have hchi := (linearIndependent_monoidHom _ _).comp (character ∘ x)
    (character_injective.comp hi)
  refine linearIndependent_iff'.mp hchi s g (funext fun q => ?_)
  rw [Finset.sum_apply]
  exact (hrow _ _).mp (D.reduction hm f r v hv _ hbase _ _)

theorem finite_card_le (hm : m + F.gap ≤ Fintype.card ι)
    (f : k →+* L) (r : F.Box m → L) :
    Finite (Subtype (D.Solution f r)) ∧
      Nat.card (Subtype (D.Solution f r)) ≤ Nat.card (ι × Fin F.d) := by
  have h := D.linearIndependent hm f r
    (fun x : Subtype (D.Solution f r) => x.prop) Subtype.val_injective
  have := h.finite
  let := Fintype.ofFinite (Subtype (D.Solution f r))
  exact ⟨h.finite, by simpa [Nat.card_eq_fintype_card, Box, mul_comm] using
    h.fintype_card_le_finrank⟩

end Batch

/-! ### Lifting all points -/

namespace Batch

open scoped DualNumber

variable {ι : Type} [Fintype ι] (D : F.Batch ι) {m : ℕ}
variable {L : Type} [Field L]

private theorem tangent_split (a : ι → k) (ha : Function.Injective a)
    (s : k[ε]) (i : ι) (hs : s.fst = a i)
    (h : ∏ j, (s - algebraMap k k[ε] (a j)) = 0) :
    s = algebraMap k k[ε] (a i) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  have hu : IsUnit (∏ j ∈ Finset.univ.erase i, (s - algebraMap k k[ε] (a j))) := by
    rw [IsUnit.prod_iff]
    intro j hj
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, hs]
    exact (sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm)).isUnit
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp h)

theorem tangent (ij : ι × Fin F.d) (y : Pair k[ε])
    (hy : ∀ i, (y i).fst = D.point ij i)
    (h : D.Solution (m := m) (algebraMap k k[ε]) 0 y) :
    ∀ i, (y i).snd = 0 := by
  obtain ⟨he,hc⟩ := h
  rw [cut, pert_zero, add_zero, eval_prodPoly] at hc
  have hx := tangent_split _ D.inj (y 0) ij.1 (hy 0) hc
  rw [eval_fiber _ _ _ hx] at he
  have hz := tangent_split _ (D.fiber _).inj (y 1) ij.2 (hy 1) he
  intro i
  fin_cases i
  · exact congrArg TrivSqZeroExt.snd hx
  · exact congrArg TrivSqZeroExt.snd hz

/-- Over a perturbed polynomial specializing to the base polynomial,
every base point lifts. -/
theorem exists_lift [IsAlgClosed L] (p : Place L k) (f : k →+* L)
    (hf : ∀ a, p.Maps (f a) a)
    (r : F.Box m → L) (hr : ∀ u, p.Maps (r u) 0)
    (ij : ι × Fin F.d) :
    ∃ x, D.Solution f r x ∧ ∀ i, p.Maps (x i) (D.point ij i) := by
  refine (p.lift_of_dual f hf rfl
    (fun t s y => ![F.eval t y, D.cut t s y])
    ?_ 0 r hr (D.point ij) ?_ ?_).imp (fun x h => ⟨⟨h.1 0,h.1 1⟩,h.2⟩)
  · intro _ _ _ _ t g s x i
    fin_cases i
    · exact F.map_eval t g x
    · exact D.map_cut t g s x
  · intro i
    fin_cases i
    · exact (D.solution_point m ij).1
    · exact (D.solution_point m ij).2
  · intro y hy h
    exact D.tangent (m := m) ij y hy ⟨h 0,h 1⟩

/-- Lifting bijection, characterized by the specialization of each point. -/
theorem exists_unique [IsAlgClosed L] (hm : m + F.gap ≤ Fintype.card ι)
    (p : Place L k) (f : k →+* L) (hf : ∀ a, p.Maps (f a) a)
    (r : F.Box m → L) (hr : ∀ u, p.Maps (r u) 0) :
    ∃ e : (ι × Fin F.d) ≃ Subtype (D.Solution f r), ∀ ij x,
      (e ij).val = x ↔ D.Solution f r x ∧ ∀ i, p.Maps (x i) (D.point ij i) := by
  choose x hx hp using D.exists_lift p f hf r hr
  let e ij : Subtype (D.Solution f r) := ⟨x ij, hx ij⟩
  have he : Function.Injective e := by
    intro ij ij' h
    have e' : x ij = x ij' := congrArg Subtype.val h
    exact D.point_injective (funext fun i => (hp ij i).unique (by rw [e']; exact hp ij' i))
  obtain ⟨_,hle⟩ := D.finite_card_le hm f r
  let := Fintype.ofFinite (Subtype (D.Solution f r))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨he, (Fintype.card_le_of_injective e he).antisymm hle⟩
  refine ⟨Equiv.ofBijective e hb, fun ij y =>
    ⟨by rintro rfl; exact ⟨hx ij, hp ij⟩, ?_⟩⟩
  rintro ⟨hy,hy'⟩
  obtain ⟨ij',h⟩ := hb.2 ⟨y,hy⟩
  have e' : x ij' = y := congrArg Subtype.val h
  obtain rfl : ij' = ij := D.point_injective
    (funext fun i => (hp ij' i).unique (by rw [e']; exact hy' i))
  exact e'

end Batch

end Plane

/-! ### Specialization along places -/

namespace Place

variable {K L : Type*} [Field K] [Field L] {p : Place K L}

lemma Maps.of_zero {x : K} {y : L} (h : p.Maps x y) (hx : x = 0) : y = 0 :=
  h.unique (by rw [hx]; exact p.zero)

lemma maps_sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → L}
    (h : ∀ i ∈ s, p.Maps (f i) (g i)) :
    p.Maps (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma maps_eval₂ {A : Type*} [CommRing A] {f : A →+* K} {g : A →+* L}
    (h : ∀ a, p.Maps (f a) (g a)) {x : K} {y : L} (hxy : p.Maps x y) (q : A[X]) :
    p.Maps (q.eval₂ f x) (q.eval₂ g y) := by
  simp only [eval₂_eq_sum_range]
  exact maps_sum _ fun _ _ => (h _).mul (hxy.pow _)

end Place

namespace Plane

variable {k : Type} [Field k] {K L : Type} [Field K] [Field L]
variable {f : k →+* K} {g : k →+* L} {p : Place K L} {x : Pair K} {y : Pair L}

theorem maps_eval (F : Plane k) (h : ∀ a, p.Maps (f a) (g a))
    (hxy : ∀ i, p.Maps (x i) (y i)) :
    p.Maps (F.eval f x) (F.eval g y) :=
  Place.maps_eval₂ (f := eval₂RingHom f (x 0)) (g := eval₂RingHom g (y 0))
    (Place.maps_eval₂ h (hxy 0)) (hxy 1) _

namespace Batch

variable {F : Plane k} {ι : Type} [Fintype ι] {D : F.Batch ι} {m : ℕ}

theorem Solution.specialize {r : F.Box m → K} {s : F.Box m → L}
    (hx : D.Solution f r x)
    (h : ∀ a, p.Maps (f a) (g a))
    (hrs : ∀ u, p.Maps (r u) (s u)) (hxy : ∀ i, p.Maps (x i) (y i)) :
    D.Solution g s y := by
  have hp : p.Maps (F.pert r x) (F.pert s y) :=
    Place.maps_sum _ fun _ _ => Place.maps_sum _ fun _ _ =>
      ((hrs _).mul ((hxy 0).pow _)).mul ((hxy 1).pow _)
  exact ⟨(F.maps_eval h hxy).of_zero hx.1,
    ((Place.maps_eval₂ h (hxy 0) D.prodPoly).add hp).of_zero hx.2⟩

end Batch

end Plane

end OAI.NumberTheory.Transcendence.RZ
