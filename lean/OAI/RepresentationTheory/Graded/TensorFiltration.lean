import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
import OAI.RepresentationTheory.Graded.QuasiIsomorphisms

/-!
Comparison of tensor differentials modulo smaller weights and the induced quasi-isomorphism
criterion.
-/

/-! Filtered complex with a tensor-shaped associated graded model. -/

namespace OAI.RepresentationTheory.Graded.FilteredComparison

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct

variable {U V W H K K' : Type}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [AddCommGroup H] [AddCommGroup K] [AddCommGroup K']
  [Module ℂ H] [Module ℂ K] [Module ℂ K']
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {A : Complex ℂ H} {B : Complex ℂ K} {B' : Complex ℂ K'}

/-! ## Projection by weight (= second degree) -/

def weightProjection (A : Complex ℂ H) (n : ℤ) : H →ₗ[ℂ] H :=
  A.toGrading.sumMaps fun i => if i.2 = n then LinearMap.id else 0

lemma weightProjection_on {i x} (hx : x ∈ A.component i) (n : ℤ) :
    weightProjection A n x = if i.2 = n then x else 0 := by
  rw [weightProjection, A.toGrading.sumMaps_apply hx]
  split <;> rfl

lemma weightProjection_chainCompatible (A : Complex ℂ H) (n : ℤ) :
    ChainCompatible A A (weightProjection A n) where
  grade _ _ hx := by rw [FilteredComparison.weightProjection_on hx]; split; exact hx; exact Submodule.zero_mem _
  d x := by
    induction x using A.toGrading.induction with
    | A => simp [*]
    | H i x hx =>
      rw [FilteredComparison.weightProjection_on hx, FilteredComparison.weightProjection_on
          (A.d_mem hx),
        show (i+step).2 = i.2 by change i.2 + 0 = _; rw [add_zero]]
      split
      · rfl
      · rw [map_zero]

variable (A K)

abbrev tensorProjection (n : ℤ) : H ⊗[ℂ] K →ₗ[ℂ] H ⊗[ℂ] K := (weightProjection A n).rTensor K

def belowWeight (n : ℤ) : Submodule ℂ (H ⊗[ℂ] K) :=
  ((region A.toGrading (fun i => i.2 < n)).subtype.rTensor K).range

variable {A K}

lemma tensorProjection_tmul {i x} (hx : x ∈ A.component i) (n : ℤ) (y : K) :
    tensorProjection K A n (x ⊗ₜ[ℂ] y) = if i.2 = n then x ⊗ₜ[ℂ] y else 0 := by
  rw [LinearMap.rTensor_tmul, FilteredComparison.weightProjection_on hx]
  split
  · rfl
  · rw [TensorProduct.zero_tmul]

lemma tensorProjection_chainCompatible (A : Complex ℂ H) (B : Complex ℂ K) (n : ℤ) :
    ChainCompatible (tensorCx A B) (tensorCx A B) (tensorProjection K A n) :=
  (weightProjection_chainCompatible A n).tensor (.id B)

lemma belowWeight_tmul {i x} (hx : x ∈ A.component i) {n : ℤ} (lt : i.2 < n) (y : K) :
    x ⊗ₜ[ℂ] y ∈ belowWeight K A n :=
  ⟨(⟨x, region_on hx lt⟩ : region A.toGrading _) ⊗ₜ[ℂ] y, rfl⟩

@[elab_as_elim]
lemma on_belowWeight {n t} (ht : t ∈ belowWeight K A n)
    {P : H ⊗[ℂ] K → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (term : ∀ i : Degree, i.2 < n → ∀ x ∈ A.component i, ∀ y : K, P (x ⊗ₜ[ℂ] y)) : P t := by
  obtain ⟨z, rfl⟩ := ht
  induction z with
  | add x y h g => rw [map_add]; exact add _ _ h g
  | tmul x y =>
    change P (x.val ⊗ₜ[ℂ] y)
    exact on_region x.property (by rwa [TensorProduct.zero_tmul])
      (fun _ _ h g => by rw [TensorProduct.add_tmul]; exact add _ _ h g)
      (fun i hi x h => term i hi x h y)

lemma tensorFiltration_mono {n m : ℤ} (h : n ≤ m) : belowWeight K A n ≤ belowWeight K A m :=
  fun _ ht => on_belowWeight ht (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun _ hi _ hx y => belowWeight_tmul hx (hi.trans_le h) y)

lemma tensorProjection_belowWeight {n t} (ht : t ∈ belowWeight K A n) :
    tensorProjection K A n t = 0 :=
  on_belowWeight ht (map_zero _) (fun _ _ h g => by rw [map_add, h, g, zero_add])
    (fun _ hi _ hx _ => by rw [tensorProjection_tmul hx, ite_eq_right hi.ne])

lemma tensorProjection_drop {n t} (ht : t ∈ belowWeight K A (n+1))
    (z : tensorProjection K A n t = 0) : t ∈ belowWeight K A n := by
  suffices t - tensorProjection K A n t ∈ belowWeight K A n from by rwa [z,sub_zero] at this
  refine on_belowWeight ht (by simp) ?_ ?_
  · intro x y h g
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ h g
  · intro i hi x hx y
    rw [tensorProjection_tmul hx]
    split
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_zero]; exact belowWeight_tmul hx (by omega) y

variable (A)

@[elab_as_elim]
lemma tensor_induction (t : H ⊗[ℂ] K) {P : H ⊗[ℂ] K → Prop}
    (_zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (term : ∀ i : Degree, ∀ x ∈ A.component i, ∀ y : K, P (x ⊗ₜ[ℂ] y)) : P t := by
  induction t with
  | add x y h g => exact add _ _ h g
  | tmul x y =>
    induction x using A.toGrading.induction with
    | A _ _ h g => rw [TensorProduct.add_tmul]; exact add _ _ h g
    | H i x hx => exact term i x hx y

lemma exists_belowWeight (t : H ⊗[ℂ] K) : ∃ n, t ∈ belowWeight K A n := by
  refine tensor_induction A t ⟨0, Submodule.zero_mem _⟩ ?_ ?_
  · rintro x y ⟨m, h⟩ ⟨n, g⟩
    exact ⟨max m n, Submodule.add_mem _ (tensorFiltration_mono (le_max_left m n) h)
      (tensorFiltration_mono (le_max_right m n) g)⟩
  · exact fun i _ hx y => ⟨i.2+1, belowWeight_tmul hx (by omega) y⟩

lemma tensorProjection_low (n : ℤ) (t : H ⊗[ℂ] K) :
    tensorProjection K A n t ∈ belowWeight K A (n+1) := by
  refine tensor_induction A t (by simp) ?_ ?_
  · intro _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  · intro i x hx y; rw [tensorProjection_tmul hx]; split
    · exact belowWeight_tmul hx (by omega) y
    · exact Submodule.zero_mem _

lemma tensorProjection_tensorProjection (n : ℤ) (t : H ⊗[ℂ] K) :
    tensorProjection K A n (tensorProjection K A n t) = tensorProjection K A n t := by
  refine tensor_induction A t (by simp) (fun _ _ h g => by rw [map_add, map_add, h, g]) ?_
  intro i x hx y; rw [tensorProjection_tmul hx]
  split
  next h => rw [tensorProjection_tmul hx, ite_eq_left h]
  next => rw [map_zero]

variable {A}

lemma belowWeight_stable (A : Complex ℂ H) (B : Complex ℂ K) (n : ℤ) :
    Subcomplex (tensorCx A B) (belowWeight K A n) := by
  have k := region_stable A (p := fun i => i.2 < n) fun i h =>
    show i.2+0 < n by omega
  exact (k.into.tensor (.id B)).range

/-- Perturbation of a tensor product, strictly lowering the auxiliary weight. -/
structure TensorFiltration (A : Complex ℂ H) (B : Complex ℂ K) (C : Complex ℂ U) where
  nonnegative_weight : SupportedIn A.toGrading (fun i => 0 ≤ i.2)
  tensorEquiv : U ≃ₗ[ℂ] H ⊗[ℂ] K
  grade : Graded.PreservesDegree C.toGrading (tensorCx A B).toGrading tensorEquiv.toLinearMap
  slope : ∀ {i x}, x ∈ A.component i → ∀ y : K,
    tensorEquiv (C.d (tensorEquiv.symm (x ⊗ₜ[ℂ] y))) - (tensorCx A B).d (x ⊗ₜ[ℂ] y) ∈
      belowWeight K A i.2

namespace TensorFiltration

variable (s : TensorFiltration A B C) {n m : ℤ}

def filtrationStep (n : ℤ) : Submodule ℂ U := (belowWeight K A n).comap s.tensorEquiv.toLinearMap

def leadingPart (n : ℤ) : U →ₗ[ℂ] H ⊗[ℂ] K := tensorProjection K A n ∘ₗ s.tensorEquiv.toLinearMap

def liftLeading (n : ℤ) : H ⊗[ℂ] K →ₗ[ℂ] U :=
  s.tensorEquiv.symm.toLinearMap ∘ₗ tensorProjection K A n

lemma filtrationStep_mono (h : n ≤ m) : s.filtrationStep n ≤ s.filtrationStep m := fun _ hx =>
  show s.tensorEquiv _ ∈ belowWeight K A m from tensorFiltration_mono h hx

lemma bounded (x : U) : ∃ n : ℕ, x ∈ s.filtrationStep n := by
  obtain ⟨i, h⟩ := exists_belowWeight A (s.tensorEquiv x)
  exact ⟨i.toNat, show s.tensorEquiv x ∈ _ from tensorFiltration_mono (by omega) h⟩

lemma base {x} (hx : x ∈ s.filtrationStep 0) : x = 0 := by
  change s.tensorEquiv x ∈ belowWeight K A 0 at hx
  apply s.tensorEquiv.injective
  rw [map_zero]
  exact on_belowWeight hx rfl (fun _ _ h g => by rw [h, g, zero_add])
    (fun _ hi y hy _ => by
      have : y = 0 := not_ne_iff.mp fun ne => hi.not_ge (s.nonnegative_weight hy ne)
      rw [this, TensorProduct.zero_tmul])

lemma drop {x} (hx : x ∈ s.filtrationStep (n+1))
    (z : s.leadingPart n x = 0) : x ∈ s.filtrationStep n :=
  show s.tensorEquiv x ∈ _ from tensorProjection_drop hx z

lemma differential_mod_lower {x} (hx : x ∈ s.filtrationStep (n+1)) :
    s.tensorEquiv (C.d x) - (tensorCx A B).d (s.tensorEquiv x) ∈ belowWeight K A n := by
  obtain ⟨t, rfl⟩ := s.tensorEquiv.symm.surjective x
  change s.tensorEquiv _ ∈ belowWeight K A (n+1) at hx

  rw [LinearEquiv.apply_symm_apply] at hx ⊢
  refine on_belowWeight hx (by simp) ?_ ?_
  · intro _ _ h g; rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ h g
  · exact fun _ hi _ hy y => tensorFiltration_mono (by omega) (s.slope hy y)

lemma stable (n) : Subcomplex C (s.filtrationStep n) where
  grade := by
    intro z x hx
    show s.tensorEquiv.toLinearMap _ ∈ belowWeight K A n
    rw [s.grade.scale]
    exact (belowWeight_stable A B n).grade z hx
  d := by
    intro x hx
    show s.tensorEquiv _ ∈ belowWeight K A n
    have h := s.differential_mod_lower (n := n) (s.filtrationStep_mono (by omega) hx)
    simpa only [sub_add_cancel] using
      Submodule.add_mem _ h ((belowWeight_stable A B n).d (show s.tensorEquiv x ∈ _ from hx))

lemma leadingPart_d {x} (hx : x ∈ s.filtrationStep (n+1)) :
    s.leadingPart n (C.d x) = (tensorCx A B).d (s.leadingPart n x) := by
  have h := tensorProjection_belowWeight (s.differential_mod_lower hx)
  rw [map_sub, (tensorProjection_chainCompatible A B n).d, sub_eq_zero] at h
  exact h

lemma leadingPart_liftLeading (n) (y) :
    s.leadingPart n (s.liftLeading n y) = tensorProjection K A n y := by
  change tensorProjection _ _ _ (s.tensorEquiv (s.tensorEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply, tensorProjection_tensorProjection]

lemma tensorProjection_leadingPart (n) (x) :
    tensorProjection K A n (s.leadingPart n x) = s.leadingPart n x :=
  tensorProjection_tensorProjection A n (s.tensorEquiv x)

lemma liftLeading_mem (n) (y) : s.liftLeading n y ∈ s.filtrationStep (n+1) := by
  show s.tensorEquiv (s.tensorEquiv.symm _) ∈ belowWeight K A _
  rw [LinearEquiv.apply_symm_apply]
  exact tensorProjection_low ..

lemma leadingPart_grade (n) :
    Graded.PreservesDegree C.toGrading (tensorCx A B).toGrading (s.leadingPart n) :=
  (tensorProjection_chainCompatible A B n).grade.comp s.grade

lemma liftLeading_grade (n) :
    Graded.PreservesDegree (tensorCx A B).toGrading C.toGrading (s.liftLeading n) := by
  intro i y hy
  refine s.grade.reflect s.tensorEquiv.injective ?_
  change s.tensorEquiv (s.tensorEquiv.symm _) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact (tensorProjection_chainCompatible A B n).grade hy

open OAI.CategoryTheory.BigradedDG (Cochain)

/-- Vanishing in low degrees, with control of primitives. -/
lemma fill {k : ℤ} (d : CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle (tensorCx A B)) k)
    {i} (lo : totalDegree i < k) {n : ℕ} {x : U} (hx : x ∈ s.filtrationStep n)
    (g : x ∈ C.component i) (z : C.d x = 0) : ∃ y ∈ s.filtrationStep n, C.d y = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero] at hx ⊢
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, s.base hx]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hx ⊢
    have zg : (tensorCx A B).d (s.leadingPart n x) = 0 := by
      rw [← s.leadingPart_d hx, z, map_zero]
    obtain ⟨w, hw⟩ := (classOf_eq_zero zg).mp (d lo (classOf_degree zg (s.leadingPart_grade n g)))
    let v := (tensorCx A B).proj (i-step) w
    have hv : (tensorCx A B).d v = s.leadingPart n x := by
      rw [d_proj, sub_add_cancel, hw]
      exact (tensorCx A B).mem_component.mp (s.leadingPart_grade n g)

    have vg : v ∈ (tensorCx A B).component (i-step) := ⟨w, rfl⟩
    have drop : x - C.d (s.liftLeading n v) ∈ s.filtrationStep n := by
      apply s.drop (Submodule.sub_mem _ hx ((s.stable _).d (s.liftLeading_mem n v)))
      rw [map_sub, s.leadingPart_d (s.liftLeading_mem n v), s.leadingPart_liftLeading,
          ← (tensorProjection_chainCompatible A B n).d, hv, s.tensorProjection_leadingPart, sub_self]
    have good : C.d (s.liftLeading n v) ∈ C.component i := by
      simpa only [sub_add_cancel] using C.d_mem (s.liftLeading_grade n vg)
    obtain ⟨y, hy, e⟩ := ih drop (Submodule.sub_mem _ g good) (by rw [map_sub, C.d_sq, z, sub_self])
    exact ⟨y + s.liftLeading n v,
      Submodule.add_mem _ (s.filtrationStep_mono (by omega) hy) (s.liftLeading_mem n v),
      by rw [map_add,e,sub_add_cancel]⟩

include s in
lemma depth {k : ℤ} (d : CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle (tensorCx A B)) k) :
    CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle C) k := by
  intro i lo x g
  obtain ⟨v, vg, z, rfl⟩ := rep_degree g
  obtain ⟨n, h⟩ := s.bounded v
  obtain ⟨w, _, e⟩ := s.fill d lo h vg z
  exact (classOf_eq_zero z).mpr ⟨w, e⟩

variable {A' : Complex ℂ W} (t : TensorFiltration A' B' D)
    {f : U →ₗ[ℂ] V}
    {a : H →ₗ[ℂ] W} {b : K →ₗ[ℂ] K'}

/-- Comparison on associated graded. -/
lemma quasiIso
    (square : ∀ x, t.tensorEquiv (f x) = TensorProduct.map a b (s.tensorEquiv x))
    (la : QuasiIso A A' a) (lb : QuasiIso B B' b)
    (lk : ChainCompatible C D f) :
    QuasiIso C D f := by
  let g := TensorProduct.map a b
  have comm (n) (w) : tensorProjection K' A' n (g w) = g (tensorProjection K A n w) := by
    refine tensor_induction A w (by simp) ?_ ?_
    · intro _ _ h p; rw [map_add, map_add, map_add, map_add, h, p]
    · intro i x hx y
      unfold g
      rw [TensorProduct.map_tmul, tensorProjection_tmul hx, tensorProjection_tmul
          (la.chainCompatible.grade hx)]
      split
      · rw [TensorProduct.map_tmul]
      · rw [map_zero]
  have pp (n) (x) : t.leadingPart n (f x) = g (s.leadingPart n x) :=
    (congrArg (tensorProjection K' A' n) (square x)).trans (comm n (s.tensorEquiv x))
  have bd (n) {x} (hx : x ∈ s.filtrationStep n) : f x ∈ t.filtrationStep n := by
    change t.tensorEquiv (f x) ∈ belowWeight K' A' n
    rw [square]
    change s.tensorEquiv x ∈ belowWeight K A n at hx
    refine on_belowWeight hx (by simp) ?_ ?_
    · intro _ _ h p; rw [map_add]; exact Submodule.add_mem _ h p
    · intro i hi x hx y; rw [TensorProduct.map_tmul]; exact belowWeight_tmul (la.chainCompatible.grade hx) hi _

  suffices fill : ∀ m : ℕ, ∀ x ∈ s.filtrationStep m, ∀ y ∈ t.filtrationStep m,
      C.d x = 0 → f x = D.d y → ∃ p q, C.d p = x ∧ f p + D.d q = y by
    refine QuasiIso.of_coneExact lk (fun _ x y _ _ => ?_)
    obtain ⟨i, hi⟩ := s.bounded x
    obtain ⟨j, hj⟩ := t.bounded y
    exact fill (max i j) x (s.filtrationStep_mono (by omega) hi) y
      (t.filtrationStep_mono (by omega) hj)
  intro m
  induction m with
  | zero =>
    rw [Nat.cast_zero]
    intro x hx y hy _ _
    exact ⟨0, 0, by simp [s.base hx, t.base hy]⟩
  | succ m ih =>
    rw [Nat.cast_succ]
    intro x hx y hy z e
    have lm : QuasiIso (tensorCx A B) (tensorCx A' B') g := la.tensor lb
    obtain ⟨p, q, hp, hq⟩ := lm.fill (x := s.leadingPart m x) (y := t.leadingPart m y)
      (by rw [← s.leadingPart_d hx, z, map_zero])
      (by rw [← t.leadingPart_d hy, ← e, pp])
    have dx : x - C.d (s.liftLeading m p) ∈ s.filtrationStep m := by
      apply s.drop (Submodule.sub_mem _ hx ((s.stable _).d (s.liftLeading_mem m p)))
      rw [map_sub, s.leadingPart_d (s.liftLeading_mem m p), s.leadingPart_liftLeading,
          ← (tensorProjection_chainCompatible A B m).d, hp, s.tensorProjection_leadingPart, sub_self]

    have dy : y - (f (s.liftLeading m p) + D.d (t.liftLeading m q)) ∈ t.filtrationStep m := by
      apply t.drop (Submodule.sub_mem _ hy (Submodule.add_mem _
        (bd _ (s.liftLeading_mem m p)) ((t.stable _).d (t.liftLeading_mem m q))))
      rw [map_sub, map_add, pp, s.leadingPart_liftLeading, ← comm, t.leadingPart_d
          (t.liftLeading_mem m q),
          t.leadingPart_liftLeading, ← (tensorProjection_chainCompatible A' B' m).d, ← map_add, hq, t.tensorProjection_leadingPart, sub_self]
    obtain ⟨p', q', hp', hq'⟩ := ih _ dx _ dy
      (by rw [map_sub, C.d_sq, z, sub_self])
      (by rw [map_sub, map_sub, map_add, D.d_sq, e, lk.d, add_zero])
    exact ⟨p' + s.liftLeading m p,q' + t.liftLeading m q,by rw [map_add,hp',sub_add_cancel],
      by rw [map_add,map_add,add_add_add_comm,hq',sub_add_cancel]⟩

/-- If unit→A crosses, the section of constants crosses. -/
lemma constants {i : ℂ →ₗ[ℂ] H}
    (ci : QuasiIso scalarDG.toComplex A i) :
    QuasiIso B C (s.tensorEquiv.symm.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ (i 1)) := by
  let r := (TensorProduct.lid ℂ K).symm
  have rC : QuasiIso B (tensorCx scalarDG.toComplex B) r.toLinearMap := quasiIso_unit B
  let flat : TensorFiltration scalarDG.toComplex B B := {
    nonnegative_weight := by
      intro j x hx ne
      have : j = 0 := not_ne_iff.mp (fun h => ne (scalarDG_vanishes h hx))
      rw [this]; exact le_rfl
    tensorEquiv := r
    grade := rC.chainCompatible.grade
    slope := by
      intro _ x hx y
      rw [show ∀ v, r (B.d v) = _ from rC.chainCompatible.d]
      simp
  }
  have sent (x) :
      s.tensorEquiv ((s.tensorEquiv.symm.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ (i 1)) x) =
      i 1 ⊗ₜ[ℂ] x := s.tensorEquiv.apply_symm_apply _
  apply flat.quasiIso s _ ci (.id _)
  · refine ⟨?_, ?_⟩
    · intro j x hx
      refine s.grade.reflect s.tensorEquiv.injective ?_
      change s.tensorEquiv _ ∈ _
      rw [sent]
      exact ((ci.tensor (.id B)).chainCompatible.grade (rC.chainCompatible.grade hx))

    · intro x
      apply s.tensorEquiv.injective
      rw [sent]
      have dmod : i 1 ⊗ₜ[ℂ] B.d x = (tensorCx A B).d (i 1 ⊗ₜ[ℂ] x) :=
        ((ci.tensor (.id B)).chainCompatible.comp rC.chainCompatible).d x
      rw [dmod]
      symm
      rw [← sub_eq_zero]
      have h := s.slope (ci.chainCompatible.grade (scalarDG_degree 1)) x
      let t := s.tensorEquiv (C.d (s.tensorEquiv.symm (i 1 ⊗ₜ[ℂ] x))) -
        (tensorCx A B).d (i 1 ⊗ₜ[ℂ] x)
      have y : s.tensorEquiv.symm t ∈ s.filtrationStep 0 := by
        change s.tensorEquiv (s.tensorEquiv.symm t) ∈ belowWeight K A 0
        rw [LinearEquiv.apply_symm_apply]
        exact h
      exact s.tensorEquiv.symm.injective ((s.base y).trans (map_zero _).symm)
  · exact sent

end TensorFiltration

end

end OAI.RepresentationTheory.Graded.FilteredComparison

/-! The two-leg comparison test. Combine two targets into their product. -/

namespace OAI.RepresentationTheory.Graded.FilteredComparison

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct

variable {U V W H K K' : Type}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [AddCommGroup H] [AddCommGroup K] [AddCommGroup K']
  [Module ℂ H] [Module ℂ K] [Module ℂ K']
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {A : Complex ℂ H} {B : Complex ℂ K} {B' : Complex ℂ K'}

section Fork

def directSumL (D : Complex ℂ V) (E : Complex ℂ W) :=
  install ((scale D.toGrading).prod (scale E.toGrading))

lemma directSumL_pair {i} {v} :
    v ∈ (directSumL D E).component i ↔ v.1 ∈ D.component i ∧ v.2 ∈ E.component i := by
  rw [mem_degree, mem_degree, mem_degree, directSumL, scale_install]
  exact ⟨fun e => ⟨fun z => congrArg Prod.fst (e z), fun z => congrArg Prod.snd (e z)⟩,
    fun h z => Prod.ext (h.1 z) (h.2 z)⟩

def directSum (D : Complex ℂ V) (E : Complex ℂ W) : Complex ℂ (V × W) where
  toGrading := directSumL D E
  d := D.d.prodMap E.d
  d_mem := fun _ _ h => directSumL_pair.mpr
    ⟨D.d_mem (directSumL_pair.mp h).1, E.d_mem (directSumL_pair.mp h).2⟩
  d_sq v := Prod.ext (D.d_sq v.1) (E.d_sq v.2)

lemma directSum_chainCompatible {f : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W}
    (hf : ChainCompatible C D f) (hg : ChainCompatible C E g) :
    ChainCompatible C (directSum D E) (f.prod g) where
  grade := fun _ _ h => directSumL_pair.mpr ⟨hf.grade h, hg.grade h⟩
  d x := Prod.ext (hf.d x) (hg.d x)

lemma directSum_fst (D : Complex ℂ V) (E : Complex ℂ W) :
    ChainCompatible (directSum D E) D (LinearMap.fst ℂ V W) :=
  ⟨fun _ _ h => (directSumL_pair.mp h).1, fun _ => rfl⟩

lemma directSum_snd (D : Complex ℂ V) (E : Complex ℂ W) :
    ChainCompatible (directSum D E) E (LinearMap.snd ℂ V W) :=
  ⟨fun _ _ h => (directSumL_pair.mp h).2, fun _ => rfl⟩

open Function in
lemma directSum_test {f : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W}
    (hf : ChainCompatible C D f) (hg : ChainCompatible C E g) :
    QuasiIso C (directSum D E) (f.prod g) ↔
      Bijective (fun x => (hf.co x, hg.co x)) := by
  let r := (directSum_fst D E).co.prod (directSum_snd D E).co
  have hb : Bijective r := by
    constructor
    · rw [injective_iff_map_eq_zero r]
      intro x e
      obtain ⟨p, z, rfl⟩ := rep x
      obtain ⟨w, hw⟩ :=
        (classOf_eq_zero (D := D) (x := p.1) (congrArg Prod.fst z)).mp (congrArg Prod.fst e)
      obtain ⟨v, hv⟩ :=
        (classOf_eq_zero (D := E) (x := p.2) (congrArg Prod.snd z)).mp (congrArg Prod.snd e)
      exact (classOf_eq_zero z).mpr ⟨(w, v), Prod.ext hw hv⟩
    · rintro ⟨x, y⟩
      obtain ⟨p, z, rfl⟩ := rep x
      obtain ⟨q, w, rfl⟩ := rep y
      exact ⟨classOf (directSum D E) (p, q) (Prod.ext z w), rfl⟩

  rw [show (fun x => (hf.co x, hg.co x)) = r ∘ (directSum_chainCompatible hf hg).co from
    funext fun x => by obtain ⟨p,z,rfl⟩ := rep x; rfl,
    hb.of_comp_iff']
  exact ⟨QuasiIso.bij_co, QuasiIso.of_co (directSum_chainCompatible hf hg)⟩

end Fork

lemma belowWeight_right {n} {w} (h : w ∈ belowWeight V A n)
    (f : V →ₗ[ℂ] W) : f.lTensor H w ∈ belowWeight W A n := by
  refine on_belowWeight h (by simp) ?_ ?_
  · intro _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  · exact fun _ hi _ hx y => belowWeight_tmul hx hi (f y)

local notation "iL" => LinearMap.lTensor H (LinearMap.inl ℂ K K')
local notation "iR" => LinearMap.lTensor H (LinearMap.inr ℂ K K')
local notation "oL" => LinearMap.lTensor H (LinearMap.fst ℂ K K')
local notation "oR" => LinearMap.lTensor H (LinearMap.snd ℂ K K')

lemma split_merge (z : H ⊗[ℂ] (K × K')) : iL (oL z) + iR (oR z) = z := by
  induction z with
  | add _ _ h g =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, h, g]
  | tmul x y =>
    change (x ⊗ₜ[ℂ] (y.1, 0)) + x ⊗ₜ[ℂ] (0, y.2) = _
    rw [← TensorProduct.tmul_add]; congr; ext <;> simp

lemma merge_L (x : H ⊗[ℂ] K) (y : H ⊗[ℂ] K') :
    oL (iL x + iR y) = x := by
  rw [map_add]
  have p : oL (iR y) = 0 := by induction y <;> simp [*]
  rw [p, add_zero]
  induction x <;> simp [*]

lemma merge_R (x : H ⊗[ℂ] K) (y : H ⊗[ℂ] K') :
    oR (iL x + iR y) = y := by
  rw [map_add]
  have p : oR (iL x) = 0 := by induction x <;> simp [*]
  rw [p, zero_add]
  induction y <;> simp [*]

variable (t : TensorFiltration A B D) (u : TensorFiltration A B' E)

def pairedTensorEquiv : (V × W) ≃ₗ[ℂ] H ⊗[ℂ] (K × K') where
  toFun v := iL (t.tensorEquiv v.1) + iR (u.tensorEquiv v.2)
  map_add' _ _ := by simp [add_add_add_comm]
  map_smul' _ _ := by simp [smul_add]
  invFun z := (t.tensorEquiv.symm (oL z), u.tensorEquiv.symm (oR z))
  left_inv x := by simp [merge_L,merge_R]
  right_inv z := by simp [split_merge]

lemma pair_grade {i} {w} (hw : w ∈ (directSum D E).component i) :
    pairedTensorEquiv t u w ∈ (tensorCx A (directSum B B')).component i := by

  have L : ChainCompatible B (directSum B B') (LinearMap.inl ℂ K K') :=
    ⟨fun _ _ h => directSumL_pair.mpr ⟨h, Submodule.zero_mem _⟩,
     fun _ => Prod.ext rfl (map_zero B'.d).symm⟩
  have R : ChainCompatible B' (directSum B B') (LinearMap.inr ℂ K K') :=
    ⟨fun _ _ h => directSumL_pair.mpr ⟨Submodule.zero_mem _, h⟩,
     fun _ => Prod.ext (map_zero B.d).symm rfl⟩
  exact Submodule.add_mem _
    (((ChainCompatible.id A).tensor L).grade (t.grade (directSumL_pair.mp hw).1))
    (((ChainCompatible.id A).tensor R).grade (u.grade (directSumL_pair.mp hw).2))

def paired : TensorFiltration A (directSum B B') (directSum D E) where
  nonnegative_weight := t.nonnegative_weight
  tensorEquiv := pairedTensorEquiv t u
  grade := fun _ _ => pair_grade t u
  slope := by
    intro i x hx y
    have sift {z} (l : oL z ∈ belowWeight K A i.2)
        (r : oR z ∈ belowWeight K' A i.2) : z ∈ belowWeight (K × K') A i.2 := by
      rw [← split_merge z]
      exact Submodule.add_mem _ (belowWeight_right l _) (belowWeight_right r _)
    have ll : ChainCompatible (tensorCx A (directSum B B')) (tensorCx A B) oL :=
      (ChainCompatible.id A).tensor (directSum_fst B B')
    have rr : ChainCompatible (tensorCx A (directSum B B')) (tensorCx A B') oR :=
      (ChainCompatible.id A).tensor (directSum_snd B B')

    apply sift
    · rw [map_sub, ll.d,
        show ∀ v, oL (pairedTensorEquiv t u v) = t.tensorEquiv v.1 from fun _ => merge_L ..]
      exact t.slope hx y.1
    · rw [map_sub, rr.d,
        show ∀ v, oR (pairedTensorEquiv t u v) = u.tensorEquiv v.2 from fun _ => merge_R ..]
      exact u.slope hx y.2

open Function in
lemma pair_transfer
    {F : Type} [AddCommGroup F] [Module ℂ F] {Q : Complex ℂ F}
    (s : TensorFiltration A Q C)
    {f : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W} {a : F →ₗ[ℂ] K} {b : F →ₗ[ℂ] K'}
    (fsq : ∀ x, t.tensorEquiv (f x) = a.lTensor H (s.tensorEquiv x))
    (gsq : ∀ x, u.tensorEquiv (g x) = b.lTensor H (s.tensorEquiv x))
    (hf : ChainCompatible C D f) (hg : ChainCompatible C E g)
    (ha : ChainCompatible Q B a) (hb : ChainCompatible Q B' b)
    (base : Bijective (fun x => (ha.co x, hb.co x))) :
    Bijective (fun x => (hf.co x, hg.co x)) := by
  rw [← directSum_test]
  apply s.quasiIso (paired t u) _ (.id A) ((directSum_test ha hb).mpr base)
    (directSum_chainCompatible hf hg)
  intro x
  change iL (t.tensorEquiv (f x)) + iR (u.tensorEquiv (g x)) = _
  rw [fsq, gsq]
  induction s.tensorEquiv x with
  | add _ _ h p =>
    rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, h, p]
  | tmul h y =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    exact split_merge (h ⊗ₜ[ℂ] (a y, b y))

end

end OAI.RepresentationTheory.Graded.FilteredComparison
