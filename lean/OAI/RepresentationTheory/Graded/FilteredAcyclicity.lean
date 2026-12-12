import OAI.RepresentationTheory.Graded.ChargeTruncation
import OAI.RepresentationTheory.Graded.FilteredComparison

/-!
Perturbations of the tensor differential preserve acyclicity under the given weight bounds.
-/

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
variable {N : Type} [Group N] {R : DilationGroup N} {α : RationalRep R.O U}

/-- Tensor the inclusion of a coefficient subspace. -/
def rightTensorImage (H : Type) [AddCommGroup H] [Module ℂ H] (S : Submodule ℂ U) :
    Submodule ℂ (H ⊗[ℂ] U) :=
  (S.subtype.lTensor H).range

lemma tmul_rightTensorImage (a : H) {S : Submodule ℂ U} {x} (hx : x ∈ S) :
    a ⊗ₜ[ℂ] x ∈ rightTensorImage H S :=
  ⟨a ⊗ₜ[ℂ] (⟨x, hx⟩ : S), rfl⟩

@[elab_as_elim]
lemma on_rightTensorImage {S : Submodule ℂ U} {v} (hv : v ∈ rightTensorImage H S)
    {P : H ⊗[ℂ] U → Prop}
    (_zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (term : ∀ a, ∀ x ∈ S, P (a ⊗ₜ[ℂ] x)) : P v := by
  obtain ⟨z, rfl⟩ := hv
  induction z with
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | tmul a x => exact term _ _ x.property

lemma rightTensorImage_mono {S T : Submodule ℂ U} (le : S ≤ T) :
    rightTensorImage H S ≤ rightTensorImage H T :=
  fun _ h => on_rightTensorImage h (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun _ _ hx => tmul_rightTensorImage _ (le hx))

lemma rightTensorImage_cycle (A : Complex ℂ H)
    {S : Submodule ℂ U} (st : Subcomplex C S)
    (acy : Subsingleton (Cohomology st.sub)) {v}
    (hv : v ∈ rightTensorImage H S) (z : (tensorCx A C).d v = 0) :
    ∃ w ∈ rightTensorImage H S, (tensorCx A C).d w = v := by
  obtain ⟨t, rfl⟩ := hv
  have lk : ChainCompatible (tensorCx A st.sub) (tensorCx A C) (S.subtype.lTensor H) :=
    (ChainCompatible.id _).tensor st.into
  have inj : Function.Injective (S.subtype.lTensor H) := by
    obtain ⟨r, hr⟩ := retract_inj S.subtype S.subtype_injective
    have h : Function.LeftInverse (r.lTensor H) (S.subtype.lTensor H) := by
      intro y
      induction y with
      | add => simp [*]
      | tmul => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,hr]
    exact h.injective
  have zt : (tensorCx A st.sub).d t = 0 := inj (by rw [lk.d, z, map_zero])
  obtain ⟨w, hw⟩ := (classOf_eq_zero zt).mp ((tensor_acyclic A acy).allEq _ _)
  exact ⟨_, ⟨w, rfl⟩, by rw [← lk.d, hw]⟩

/-- If the action is trivial modulo a lower stage, the entire twist lands lower. -/
lemma rightTensorImage_twist (h : R.CompatibleAction C α)
    {S T : Submodule ℂ U}
    (acts : ∀ x ∈ T, ∀ g, α g x - x ∈ S)
    {v} (hv : v ∈ rightTensorImage (R.Form True) T) :
    ((R.twistingCochain_tau True).cx h).d v - (tensorCx (R.form True).toComplex C).d v ∈
    rightTensorImage (R.Form True) S := by
  refine on_rightTensorImage hv (by simp) ?_ ?_
  · intro _ _ h g
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ h g
  · intro a x hx
    have pol : IsPolynomial R.O (fun g => (⟨α g x - x, acts x hx g⟩ : S)) :=
      IsPolynomial.subtype ((α.poly x).sub (IsPolynomial.const x))
    obtain ⟨ι, _, c, w, r⟩ := pol.expansion
    have rr : Expansion (fun g => α g x - x) c (fun i => (w i).val) := r.map S.subtype
    have row := (rr.add (Expansion.const R.O x)).congr
      (f' := fun g => α g x) (fun g => sub_add_cancel _ _)
    rw [(R.twistingCochain_tau True).d_tmul h a row, tensor_d, add_sub_cancel_left]
    apply Submodule.sum_mem
    rintro (i | _) _
    · exact tmul_rightTensorImage _ (w i).property
    · simp

lemma acyclic_perturb (h : R.CompatibleAction C α)
    (S : ℕ → Submodule ℂ U)
    (mono : Monotone S)
    (ex : ∀ x, ∃ n, x ∈ S n)
    (base : ∀ x ∈ S 0, x = 0)
    (st : ∀ n, Subcomplex C (S n))
    (acy : ∀ n, Subsingleton (Cohomology (st n).sub))
    (acts : ∀ n, ∀ x ∈ S (n+1), ∀ g, α g x - x ∈ S n) :
    Subsingleton (Cohomology ((R.twistingCochain_tau True).cx h)) := by
  let L := (R.twistingCochain_tau True).cx h
  let A := (R.form True).toComplex
  let M := tensorCx A C
  let F (n) := rightTensorImage (R.Form True) (S n)
  have m : Monotone F := fun _ _ i => rightTensorImage_mono (mono i)
  have bdd (v) : ∃ n, v ∈ F n := by
    induction v with
    | add _ _ a b =>
      obtain ⟨i, hi⟩ := a
      obtain ⟨j, hj⟩ := b
      exact ⟨max i j, Submodule.add_mem _ (m (le_max_left i j) hi) (m (le_max_right i j) hj)⟩
    | tmul a x =>
      obtain ⟨i, hi⟩ := ex x
      exact ⟨i, tmul_rightTensorImage _ hi⟩
  suffices fill : ∀ n, ∀ v ∈ F n, L.d v = 0 → ∃ w, L.d w = v by
    have z (c : Cohomology L) : c = 0 := by
      obtain ⟨v, k, rfl⟩ := rep c
      obtain ⟨n, hn⟩ := bdd v
      exact (classOf_eq_zero k).mpr (fill n v hn k)
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  intro n
  induction n with
  | zero =>
    intro v hv z
    have vs : v = 0 :=
      on_rightTensorImage hv rfl (fun _ _ h g => by rw [h, g, zero_add])
        (fun _ x hx => by rw [base x hx, TensorProduct.tmul_zero])
    exact ⟨0, (map_zero _).trans vs.symm⟩
  | succ n ih =>
    intro v hv z
    have drop {v} (hv : v ∈ F (n+1)) : M.d v - L.d v ∈ F n := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ (rightTensorImage_twist h (acts n) hv)
    have low : M.d v ∈ F n := by
      simpa only [z, sub_zero] using drop hv
    obtain ⟨u, hu, du⟩ := rightTensorImage_cycle A (st n) (acy n) low (M.d_sq v)
    have z' : M.d (v-u) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr du.symm
    obtain ⟨w, hw, dw⟩ := rightTensorImage_cycle A (st (n+1)) (acy (n+1))
      (Submodule.sub_mem _ hv (m (Nat.le_succ _) hu)) z'
    change M.d w = _ at dw
    have low' : v - L.d w ∈ F n := by
      have eq : v - L.d w = M.d w - L.d w + u := by rw [dw]; abel
      rw [eq]
      exact Submodule.add_mem _ (drop hw) hu
    obtain ⟨t, dt⟩ := ih _ low' (by rw [map_sub, L.d_sq, z, sub_self])
    exact ⟨t+w, by rw [map_add, dt, sub_add_cancel]⟩

end

end OAI.RepresentationTheory.Graded.FilteredComparison

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex Algebraic
open OAI.CategoryTheory.BigradedDG (Cochain)
open scoped TensorProduct

attribute [-instance] Algebra.TensorProduct.instNonUnitalNonAssocSemiring
    Algebra.TensorProduct.instNonAssocSemiring
    Algebra.TensorProduct.instNonUnitalSemiring
    Algebra.TensorProduct.instSemiring
    Algebra.TensorProduct.instNonUnitalNonAssocRing
    Algebra.TensorProduct.instNonAssocRing
    Algebra.TensorProduct.instNonUnitalRing
    Algebra.TensorProduct.instCommSemiring
    Algebra.TensorProduct.instRing
    Algebra.TensorProduct.instCommRing
    Algebra.TensorProduct.instAlgebra
    Algebra.TensorProduct.instAddCommGroupWithOne

variable {U H K : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup K]
  [Module ℂ U] [Module ℂ H] [Module ℂ K]
  {C : Complex ℂ U} {A : Complex ℂ H} {B : Complex ℂ K}

variable {N : Type} [Group N] {R : DilationGroup N} {α : RationalRep R.O U}

namespace FilteredComparison

namespace TensorFiltration

variable (s : TensorFiltration A B C)

/-- Filtered piece of good truncation. -/
def filteredCap (n : ℤ) (j : ℕ) : Submodule ℂ (ChargeTruncation.truncation C n) :=
  (s.filtrationStep j).comap (ChargeTruncation.truncation C n).subtype

lemma filteredCap_stable (n : ℤ) (j : ℕ) :
    Subcomplex (ChargeTruncation.cx C n) (s.filteredCap n j) where
  grade := by
    intro z x hx
    apply Submodule.mem_comap.mpr
    rw [(ChargeTruncation.into C n).grade.scale]
    exact (s.stable j).grade z hx
  d _ hx := (s.stable j).d hx

lemma filteredCap_acyclic {k} (d : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle (tensorCx A B)) k)
    {n} (lo : n < k) (j : ℕ) :
    Subsingleton (Cohomology (s.filteredCap_stable n j).sub) := by
  suffices z : ∀ v : Cohomology (s.filteredCap_stable n j).sub, v = 0 by
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  intro v
  induction v using (cohomologyGrading (s.filteredCap_stable n j).sub).induction with
  | A => simp [*]
  | H i v hv =>
    obtain ⟨x, g, z, rfl⟩ := rep_degree hv
    by_cases u : x.val = 0
    · have : x = 0 := Subtype.ext u
      subst x
      exact classOf_zero _
    apply (classOf_eq_zero z).mpr
    have g' := (s.filteredCap_stable n j).into.grade g
    have g'' := (ChargeTruncation.into C n).grade g'
    have hi := ChargeTruncation.within C n g' u
    obtain ⟨w, hw, dw⟩ := s.fill d (hi.trans_lt lo) (n := j) x.property g''
      (congrArg (fun t => t.val.val) z)
    have l : totalDegree (i-step) < n := by
      have e : totalDegree (i-step) + 1 = totalDegree i := by
        change _ + totalDegree step = _
        rw [← totalDegree_add, sub_add_cancel]
      omega
    refine ⟨⟨⟨C.proj (i-step) w, ChargeTruncation.low ⟨_, rfl⟩ l⟩,
      (s.stable j).grade.proj _ hw⟩, Subtype.ext (Subtype.ext ?_)⟩
    change C.d (C.proj _ w) = x.val.val
    rw [d_proj, sub_add_cancel, dw]
    exact C.mem_component.mp g''

lemma acyclic (h : R.CompatibleAction C α) {k} (d : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow
      (Cochain.bundle (tensorCx A B)) k)
    (acts : ∀ j, ∀ x ∈ s.filtrationStep (j+1), ∀ g, α g x - x ∈ s.filtrationStep j)
    {n} (lo : n < k) :
    Subsingleton (Cohomology ((R.twistingCochain_tau True).cx
          (ChargeTruncation.compatibleAction h n))) := by
  refine acyclic_perturb (ChargeTruncation.compatibleAction h n) (s.filteredCap n) ?_ ?_ ?_
    (s.filteredCap_stable n) (s.filteredCap_acyclic d lo) ?_
  · exact fun _ _ le x hx => show x.val ∈ _ from s.filtrationStep_mono (by omega) hx
  · exact fun x => s.bounded x.val
  · intro x hx
    change x.val ∈ s.filtrationStep (0 : ℕ) at hx
    rw [Nat.cast_zero] at hx
    exact Subtype.ext (s.base hx)
  · intro j x hx g
    change x.val ∈ s.filtrationStep (j+1 : ℕ) at hx
    rw [Nat.cast_succ] at hx
    exact acts _ x.val hx g

end TensorFiltration

private lemma split_diff (S : Submodule ℂ U) {x y a b}
    (hx : x - a ∈ S) (hy : y - b ∈ S) : x + y - (a + b) ∈ S := by
  rw [add_sub_add_comm]
  exact S.add_mem hx hy

lemma cofree_trivial (pos : R.Positive)
    {j} {t : R.cofree K} (ht : t ∈ belowWeight K R.coordDG.toComplex (j+1))
    (g : N) :
    R.cofreeAct K g t - t ∈ belowWeight K R.coordDG.toComplex j := by
  refine on_belowWeight ht (by simp) ?_ ?_
  · intro _ _ h k
    rw [map_add]
    exact split_diff (belowWeight K R.coordDG.toComplex j) h k
  intro i hi f hf y
  rw [R.cofree_tmul, ← TensorProduct.sub_tmul]
  by_cases z : f = 0
  · simp [z]

  obtain ⟨n, rfl⟩ := R.within hf z
  obtain ⟨_, _, c, d, cop, data⟩ := R.cop hf
  have e (u) : R.translate u f = _ := cop.right_orbitExpansion R.regular u
  have diff : R.translate g f - f = R.translate g f - R.translate 1 f := by simp
  rw [diff, e, e, ← Finset.sum_sub_distrib, TensorProduct.sum_tmul]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a, b, rfl, ha, hb, _⟩ := data i
  by_cases low : a = 0
  · rw [low, Nat.cast_zero, loop_zero] at ha
    rw [← R.positive_scalar pos ha]
    simp
  rw [← sub_smul, TensorProduct.smul_tmul]
  exact belowWeight_tmul (A := R.coordDG.toComplex) hb
    (by simp only [loop_Q] at hi ⊢;omega) _

end FilteredComparison

namespace DgAction.CofreeComparison
open FilteredComparison

variable {s : DgAction (R.form True) B} {l : U →ₗ[ℂ] K}

lemma acyclic_cap {h : R.CompatibleAction C α} (p : s.CofreeComparison h l)
    (pos : R.Positive)
    {k} (d : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle B) k) {n} (lo : n < k) :
    Subsingleton (Cohomology ((R.twistingCochain_tau True).cx
          (ChargeTruncation.compatibleAction h n))) := by
  refine (cofreeFiltration p pos).acyclic h (cofreeComplex_depth d R) ?_ lo
  intro j x hx g
  change (cofreeEquiv p).toLinearMap (α g x - x) ∈ belowWeight K R.coordDG.toComplex j
  rw [map_sub, cofreeEquiv_equivariant p g x]
  exact cofree_trivial pos hx g

variable {G P : Type} [Group G] [Group P] {O : CoordinateRing G}
  {S : DilationGroup P} {β : RationalRep S.O U} {T : SemidirectProduct S R O}

lemma acyclic_bare {h : S.CompatibleAction C β} (p : s.CofreeComparison (T.compatibleAction h) l)
    {k} (d : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle B) k) {n} (lo : n < k) :
    Subsingleton (Cohomology (T.fullCE (ChargeTruncation.compatibleAction h n))) :=
  acyclic_cap p T.positive d lo

end DgAction.CofreeComparison

end

end OAI.RepresentationTheory.Graded
