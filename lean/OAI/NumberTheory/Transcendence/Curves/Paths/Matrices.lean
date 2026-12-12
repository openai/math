module

public import OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]

/-- Matrix in word coordinates. -/
abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)

variable (f : TWords R α n →ₗ[R] TWords R β m)

theorem toMatrix_apply (v : Word β m) (w : Word α n) :
    toMatrix f v w = f (W w) v := by
  simp [toMatrix, LinearMap.toMatrix_apply]

theorem toMatrix_mulVec (x : TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff := by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x

theorem toMatrix_ofFn (x : Word α n → R) :
    toMatrix f *ᵥ x = (f (ofFn x)).coeff :=
  toMatrix_mulVec _ _

theorem toMatrix_comp [DecidableEq β] (g : TWords R β m →ₗ[R] TWords R γ k) :
    toMatrix (g.comp f) = toMatrix g * toMatrix f :=
  LinearMap.toMatrix_comp ..

theorem toMatrix_id :
    toMatrix (LinearMap.id : TWords R α n →ₗ[R] TWords R α n) = 1 := LinearMap.toMatrix_id _

theorem isUnit_toMatrix (g : TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)

theorem toMatrix_symm_apply (A : Matrix (Word β m) (Word α n) R) (x : TWords R α n) :
    toMatrix.symm A x = ofFn (A *ᵥ x.coeff) := by
  apply coeff_injective
  rw [← toMatrix_mulVec, LinearEquiv.apply_symm_apply]

theorem toMatrix_map_iff [CommRing S] (g : TWords S α n →ₗ[S] TWords S β m)
    (φ : R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x, map φ (f x) = g (map φ x) := by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i, j]
    | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
    | word l hl =>
      ext q hq
      rw [map_W, map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q, hq⟩ ⟨l, hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, ← map_apply, h, map_W]

/-- Square case: invertible matrix of a linear equivalence in word coordinates. -/
abbrev toGL (e : TWords R α n ≃ₗ[R] TWords R α n) : GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e

variable (e d : TWords R α n ≃ₗ[R] TWords R α n)

theorem toGL_val : (toGL e).val = toMatrix e.toLinearMap := rfl

theorem toGL_symm : toGL e.symm = (toGL e)⁻¹ := LinearEquiv.toGL_symm ..

theorem toGL_refl :
    toGL (.refl R (TWords R α n)) = 1 := LinearEquiv.toGL_refl _

theorem toGL_trans : toGL (e.trans d) = toGL d * toGL e :=
  LinearEquiv.toGL_trans _ _ _ e d

theorem toGL_map_iff [CommRing S] (e' : TWords S α n ≃ₗ[S] TWords S α n)
    (φ : R →+* S) :
    GeneralLinearGroup.map φ (toGL e) = toGL e' ↔
      ∀ x, map φ (e x) = e' (map φ x) :=
  Units.ext_iff.trans (toMatrix_map_iff e.toLinearMap e'.toLinearMap φ)

theorem toMatrix_triangular_iff :
    (∀ v w, v.val.length < w.val.length → toMatrix f v w = 0) ↔
      (∀ x i, x.OrderGE i → (f x).OrderGE i) := by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, smul_apply]
    by_cases hw : w.val.length < i
    · rw [hx _ hw, zero_smul]
    by_cases hm : v.length ≤ m
    · rw [← toMatrix_apply f ⟨v, hm⟩ w, h _ _ (hv.trans_le (not_lt.mp hw)), smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm), smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw

end

/-! ## Leading terms -/

theorem OrderGE.mul_append {f g : Series R α b} {l q : List α}
    (hf : f.OrderGE l.length) (hg : g.OrderGE q.length)
    (h : b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q := by
  rw [mul_apply _ _ h, sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hg _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]

theorem OrderGE.leading_mul_left {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (g * f) l = aug g * f l := by
  by_cases h : b.Allows l.length
  · exact OrderGE.mul_append (l := []) (orderGE_zero _) hf h
  · rw [apply_long _ h, apply_long _ h, mul_zero]

theorem OrderGE.leading_mul_right {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (f * g) l = f l * aug g := by
  by_cases h : b.Allows l.length
  · simpa [aug_apply] using hf.mul_append (q := []) (orderGE_zero g) (by simpa)
  · rw [apply_long _ h, apply_long _ h, zero_mul]

theorem mul_single_letter (f g : Series R α b) (i : α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g := by
  by_cases h : b.Allows [i].length
  · simp [mul_apply _ _ h, sum_splits_cons, aug_apply]
  · simp [apply_long _ h]

theorem prod_leading {x : α → Series R β b} (hx : ∀ i, aug (x i) = 0)
    {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l := [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq

section
variable [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)

theorem subst_leading {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    subst x hx (W l) q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  rw [subst_W, prod_leading hx he hq]

end

theorem prod_triangle [DecidableEq α]
    {x : α → Series R α b} (hx : ∀ i, aug (x i) = 0)
    {r : R} (hd : b.Allows 1 → ∀ j i, x i [j] = if j = i then r else 0)
    {l q : List α} (he : q.length ≤ l.length) (hq : b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0 := by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he, ite_eq_right (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons, List.prod_cons, hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h : j = i <;> simp [h, pow_succ']

theorem subst_single [Fintype α]
    (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (j : β) :
    subst x hx f [j] = ∑ i, x i [j] * f [i] := by
  have ht (i : α) : aug (tail i f) = f [i] := tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter, hx, ht]

/-! ## Invertibility by linear terms -/

theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x : α → TWords R α n) (hx : ∀ i, aug (x i) = 0)
    (hd : 1 ≤ n → ∀ j i, x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx) := by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b := fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply, AlgHom.toLinearMap_apply, subst_W, Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]

section
variable [Fintype α] [Finite β] [DecidableEq β]

private theorem bijective_subst_comp
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (y : β → TWords R α n) (hy : ∀ i, aug (y i) = 0)
    (h : 1 ≤ n →
      Matrix.of (fun j i => x i [j]) * Matrix.of (fun j i => y i [j]) = 1) :
    Bijective (subst x hx ∘ subst y hy) := by
  simp only [Function.comp_def, subst_subst]
  apply bijective_subst_id_linear
  intro hn j i
  rw [subst_single, ← Matrix.one_apply, ← h hn]
  rfl

end

/-- Invertible linear terms suffice to make a substitution invertible. -/
theorem bijective_subst [Fintype α] [Finite β]
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (h : 1 ≤ n → Bijective (Matrix.of (fun j i => x i [j])).mulVec) :
    Bijective (subst x hx) := by
  classical
  let := Fintype.ofFinite β
  let M := Matrix.of (fun j i => x i [j])
  obtain ⟨N, hN⟩ : ∃ N : Matrix α β R, 1 ≤ n → M * N = 1 ∧ N * M = 1 := by
    by_cases hn : 1 ≤ n
    · have hM : Bijective M.mulVec := h hn
      obtain ⟨N,hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM.2
      refine ⟨N, fun _ => ⟨hN, Matrix.ext_of_mulVec_single fun i => hM.1 ?_⟩⟩
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hN, Matrix.one_mul, Matrix.mul_one]
    · exact ⟨0, fun h => (hn h).elim⟩
  let y (j : β) : TWords R α n := ∑ i, N i j • X i
  have hy : ∀ j, aug (y j) = 0 := by simp [y]
  have hy' (hn : 1 ≤ n) : Matrix.of (fun i j => y j [i]) = N := by
    ext; simp [y, hn]
  constructor
  · exact (bijective_subst_comp y hy x hx (fun hn => by rw [hy' hn]; exact (hN hn).2)).1.of_comp
  · exact (bijective_subst_comp x hx y hy (fun hn => by rw [hy' hn]; exact (hN hn).1)).2.of_comp



/-! ## Left regular representation -/

section
variable [Finite α] [DecidableEq α]

/-- Left multiplication matrix as an algebra homomorphism. -/
abbrev leftMatrix : TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)

variable (f : TWords R α n)

theorem leftMatrix_eq : leftMatrix f = toMatrix (LinearMap.mulLeft R f) := rfl

theorem leftMatrix_apply (v w : Word α n) :
    leftMatrix f v w = (f * W w : TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _

theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _

theorem map_leftMatrix [CommRing S] (φ : R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f) := by
  ext; simp [leftMatrix_apply, ← map_apply]

theorem blockUnitriangular_leftMatrix (hf : aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length) := by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R := R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf, Matrix.one_apply, BWord.ext_iff, eq_comm]

end

end Series

open Series

variable {C : Type*} [TopologicalSpace C] [CommRing R]

theorem PathSeries.app_trans_single (s : PathSeries C R β n)
    {x y z : C} (p : πpath x y) (q : πpath y z) (j : β) :
    s.app (p.trans q) [j] = s.app p [j] + s.app q [j] := by
  simp [mul_single_letter]

namespace PathBasis

section
variable (b : PathBasis C α) (s : PathSeries C R β n)

/-- Matrix on the first graded piece (zero if truncated before length one). -/
def firstMatrix (x : C) : Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])

theorem firstMatrix_change_point (x y : C) :
    b.firstMatrix s x = b.firstMatrix s y := by
  ext j i
  simp only [firstMatrix, Matrix.of_apply]
  have h := s.app_trans_single (b.refPath x y) (b.refPath y x) j
  rw [b.refPath_trans, b.refPath_self, s.app_refl, Series.one_apply, ite_eq_right (by simp)] at h
  rw [b.gen_change_point y x, s.app_trans_single, s.app_trans_single,
      add_left_comm, ← h, add_zero]

private theorem single_gen_sub (x : C) (j : β) (i : α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i := by
  simp [firstMatrix]

theorem liftLoop_single [Fintype α] (x : C) (f : TWords R α n) (j : β) :
    b.liftLoop s x f [j] = ∑ i, b.firstMatrix s x j i * f [i] := by
  simp only [liftLoop, subst_single, single_gen_sub]

theorem lift_single [Fintype α] (x y : C) (f : TWords R α n) (j : β) :
    b.lift s x y f [j] =
      (∑ i, b.firstMatrix s x j i * f [i]) + s.app (b.refPath x y) [j] * aug f := by
  simp [lift_apply, mul_single_letter, liftLoop_single]

theorem bijective_liftLoop [Fintype α] [Finite β] (x : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.liftLoop s x) := by
  apply bijective_subst
  simp only [single_gen_sub]
  exact h

theorem bijective_lift [Fintype α] [Finite β] (x y : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.lift s x y) :=
  (IsUnit.isUnit_iff_mulLeft_bijective.mp (s.isUnit_app (b.refPath x y))).comp
    (b.bijective_liftLoop s x h)

theorem lift_leading [Finite α] (x y : C)
    {l : List α} {q : List β} (he : q.length = l.length) (hq : q.length ≤ n) :
    b.lift s x y (W l) q = (List.zipWith (b.firstMatrix s x) q l).prod := by
  rw [lift_apply, liftLoop, ((orderGE_W l).subst _ _ |>.mono he.le).leading_mul_left,
      s.aug_app, one_mul, subst_leading _ _ he (Bound.fin_allows.mpr hq)]
  simp only [single_gen_sub]

variable [Finite α] [Finite β] [DecidableEq α]

theorem toMatrix_lift_leading (x y : C) (v : Word β n) (w : Word α n)
    (he : v.val.length = w.val.length) :
    toMatrix (b.lift s x y) v w = (List.zipWith (b.firstMatrix s x) v.val w.val).prod := by
  rw [toMatrix_apply, lift_leading _ _ _ _ he v.isLe]

theorem toMatrix_lift_triangular (x y : C) (v : Word β n) (w : Word α n)
    (h : v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h

theorem tri_lift (s : PathSeries C R α n) (x y : C) {r : R}
    (hd : 1 ≤ n → ∀ j i, b.firstMatrix s x j i = if j = i then r else 0)
    (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    toMatrix (b.lift s x y) v w = if v = w then r ^ w.val.length else 0 := by
  rw [toMatrix_apply, lift_apply, liftLoop,
      ((orderGE_W _).subst _ _ |>.mono he).leading_mul_left, s.aug_app, one_mul,
      subst_W, prod_triangle (r := r) (by simp) _ he v.isLe]
  · simp only [BWord.ext_iff]
  · simpa only [single_gen_sub, Bound.fin_allows] using hd

variable [DecidableEq β]

/-- Moving the second endpoint. -/
theorem toMatrix_lift_mul_leftMatrix (x y z : C) (u : TWords R α n) :
    toMatrix (b.lift s x z) * leftMatrix u =
      leftMatrix (b.lift s y z u) * toMatrix (b.lift s x y) := by
  rw [leftMatrix_eq, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun v => b.lift_mul s x y z u v)

end

section
variable (b : PathBasis C α) [Finite α] [DecidableEq α]

/-- Transport matrix. -/
def transportGL (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C α)
    (a : C) {x y : C} (p : πpath x y) : GL (Word α n) R :=
  toGL (b.transport R n b' a p)

variable (b' : PathBasis C α) (a : C) {x y z : C}

theorem transportGL_val (p : πpath x y) :
    (b.transportGL R n b' a p).val = toMatrix (b.transport R n b' a p).toLinearMap := rfl

@[simp] theorem transportGL_refl (x : C) :
    b.transportGL R n b a (Path.Homotopic.Quotient.refl x) = 1 := by
  rw [transportGL, transport_refl, changeBasis_self, toGL_refl]

theorem transportGL_mul (b'' : PathBasis C α) (p : πpath x y) (q : πpath y z) :
    b'.transportGL R n b'' a q * b.transportGL R n b' a p =
      b.transportGL R n b'' a (p.trans q) := by
  rw [transportGL, transportGL, transportGL, ← toGL_trans]
  exact congrArg _ (LinearEquiv.ext fun v => b.transport_transport b' b'' a p q v)

theorem transportGL_symm (p : πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹ := by
  rw [transportGL, transportGL, ← toGL_symm, transport_symm]

@[simp] theorem map_transportGL [CommRing S] (φ : R →+* S) (p : πpath x y) :
    GeneralLinearGroup.map φ (b.transportGL R n b' a p) =
      b.transportGL S n b' a p :=
  (toGL_map_iff ..).mpr (b.map_transport b' φ a p)

theorem transportGL_same (p : πpath x y) :
    (b.transportGL R n b a p).val = leftMatrix (b.betti R n p) := by
  rw [transportGL_val, leftMatrix_eq]
  exact congrArg _ (LinearMap.ext fun v => b.transport_same a p v)

theorem toMatrix_lift_mul_transportGL [Finite β] [DecidableEq β]
    (s : PathSeries C R β n) (p : πpath x y) :
    toMatrix (b'.lift s a y) * (b.transportGL R n b' a p).val =
      leftMatrix (s.app p) * toMatrix (b.lift s a x) := by
  rw [transportGL_val, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  apply congrArg
  exact b.betti_ext a x (by simp [-betti_trans])

end

/-! ## A basis of actual paths

When assigning word coordinates, `W l` represents an integral linear combination
of paths (expand each letter as class of generator minus 1). It can also be
useful to have a basis of *single* paths.
-/

section
variable (b : PathBasis C α)

/-- Path corresponding to a positive word. -/
def wordPath (x y : C) (l : List α) : πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)

@[simp] theorem equiv_wordPath (x y : C) (l : List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _

@[simp] theorem wordPath_nil (x y : C) :
    b.wordPath x y [] = b.refPath x y := rfl

theorem wordPath_append (x y z : C) (l t : List α) :
    b.wordPath x z (l ++ t) = (b.wordPath x y t).trans (b.wordPath y z l) :=
  b.equiv.injective (by simp)

theorem wordPath_cons (x y : C) (i : α) (l : List α) :
    b.wordPath x y (i :: l) = (b.wordPath x y l).trans (b.gen y i) :=
  b.equiv.injective (by simp)

theorem betti_wordPath (x y : C) (l : List α) :
    b.betti R n (b.wordPath x y l) =
      (l.map (fun i => 1 + X i)).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [wordPath_cons, betti_trans, betti_gen, ih, List.map_cons, List.prod_cons]

end

end PathBasis

namespace Series

theorem positiveWord_tri [DecidableEq α]
    (l q : List α) (he : l.length ≤ q.length) (hq : q.length ≤ n) :
    ((l.map (fun i => 1 + X i)).prod : TWords R α n) q = if q = l then 1 else 0 := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    have hne : j :: q ≠ l := by rintro rfl; simp at he
    rw [List.map_cons, List.prod_cons, add_mul, one_mul, Series.add_apply,
        ih _ (by simp; omega) hq, ite_eq_right hne, zero_add,
        X_mul_apply_cons _ _ _ (Bound.fin_allows.mpr hq), ih _ he (le_trans (by simp) hq)]
    by_cases h : i = j <;> simp [h, Ne.symm]

variable [Finite α]

theorem bijective_positiveWord :
    Bijective (constr (R := R) (n := n)
      (fun w : Word α n => ((w.val.map (fun i => 1 + X i)).prod : TWords R α n))) := by
  classical
  apply (isUnit_toMatrix _).mp
  apply BlockUnitriangular.isUnit (b := fun w => w.val.length)
  intro v w h
  rw [toMatrix_apply, constr_W _ w.isLe,
      positiveWord_tri _ _ (le_of_not_gt h) v.isLe, Matrix.one_apply]
  simp [BWord.ext_iff]

/-- Alternative integral basis using single paths. -/
def positiveWordBasis (R α : Type*) [CommRing R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  (basis R α n).map (.ofBijective _ bijective_positiveWord)

theorem positiveWordBasis_apply (w : Word α n) :
    positiveWordBasis R α n w = (w.val.map (fun i => 1 + X i)).prod := by
  rw [positiveWordBasis, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      basis_apply, constr_W _ w.isLe]

end Series

namespace PathBasis

variable (b : PathBasis C α) [Finite α]

theorem betti_wordPath_basis (x y : C) (w : Word α n) :
    b.betti R n (b.wordPath x y w) = positiveWordBasis R α n w := by
  rw [positiveWordBasis_apply, betti_wordPath]

theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩

theorem matrix_ext (x y : C) {A B : Matrix β (Word α n) R}
    (h : ∀ p : πpath x y, A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := (coeffEquivₗ R).surjective (Pi.single i (1 : R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add, mulVec_add, mulVec_add, i, j]
  | smul _ _ i => rw [map_smul, mulVec_smul, mulVec_smul, i]
  | path p => exact h p

end PathBasis

namespace Series

variable [CommRing S] [Algebra S R]

/-- Scalar extension on series. -/
abbrev extendScalars (S R : Type*) [CommRing S] [CommRing R] [Algebra S R] :
    Series S α b →ₐ[S] Series R α b :=
  mapₐ (Algebra.ofId S R)

theorem extendScalars_apply (f : Series S α b) :
    extendScalars S R f = map (algebraMap S R) f := rfl

end Series

namespace PathBasis

variable (b : PathBasis C α) [Finite α]

/-- Path classes and word columns have the same smaller-ring span. -/
theorem span_apply [CommRing S] [Algebra S R] {M : Type*} [AddCommMonoid M] [Module S M]
    (x y : C) (f : TWords R α n →ₗ[S] M) :
    Submodule.span S (Set.range (fun p : πpath x y => f (b.betti R n p))) =
      Submodule.span S (Set.range (fun w : Word α n => f (W w))) := by
  let g := f.comp (extendScalars S R).toLinearMap
  have hp : Set.range (fun p : πpath x y => f (b.betti R n p)) =
      g '' Set.range (b.betti S n : πpath x y → _) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  have hw : Set.range (fun w : Word α n => f (W w)) =
      g '' Set.range (basis S α n) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  rw [hp, hw, ← Submodule.map_span, ← Submodule.map_span, span_betti, Module.Basis.span_eq]

theorem span_app [CommRing S] [Algebra S R]
    (s : PathSeries C R β n) (x y : C) :
    Submodule.span S (Set.range (s.app : πpath x y → _)) =
      Submodule.span S (Set.range (fun w : Word α n => b.lift s x y (W w))) := by
  simpa using b.span_apply x y ((b.lift s x y).restrictScalars S)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
