import OAI.RepresentationTheory.Graded.Shapiro
import OAI.RepresentationTheory.Graded.TensorFiltration

/-!
Weight filtrations compare twisted and cofree complexes and descend quasi-isomorphisms.
-/

/-! Cohomology support of a tensor product. -/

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

/-- A projection to cohomology preserving grading. -/
def cohomologyProjection (C : Complex ℂ U) : U →ₗ[ℂ] Cohomology C :=
  C.toGrading.sumMaps fun i => (cohomologyGrading C).proj i ∘ₗ extendClass C

lemma cohomologyProjection_on {i x} (hx : x ∈ C.component i) (z : C.d x = 0) :
    cohomologyProjection C x = classOf C x z := by
  rw [cohomologyProjection, C.toGrading.sumMaps_apply hx, LinearMap.comp_apply,
      extendClass_eq z, (cohomologyGrading C).mem_component.mp (classOf_degree z hx)]

lemma cohomologyProjection_chainCompatible (C : Complex ℂ U) :
    ChainCompatible C (cohomologyComplex C) (cohomologyProjection C) where
  grade i x hx := by
    rw [cohomologyProjection, C.toGrading.sumMaps_apply hx]
    exact ⟨_, rfl⟩
  d x := by
    change cohomologyProjection C (C.d x) = 0
    induction x using C.toGrading.induction with
    | A => simp [*]
    | H i x hx =>
      rw [cohomologyProjection_on (C.d_mem hx) (C.d_sq x), classOf_eq_zero]
      exact ⟨_, rfl⟩

lemma crosses_cohomologyProjection (C : Complex ℂ U) :
    QuasiIso C (cohomologyComplex C) (cohomologyProjection C) := by
  refine QuasiIso.of_coneExact (cohomologyProjection_chainCompatible C) (fun i x y hx hy z e => ?_)
  change cohomologyProjection C x = 0 at e
  obtain ⟨w, hw⟩ := (classOf_eq_zero z).mp ((cohomologyProjection_on hx z).symm.trans e)
  let v := C.proj i w
  obtain ⟨b, hb, db, cb⟩ := rep_degree (Submodule.sub_mem _ hy
    ((cohomologyProjection_chainCompatible C).grade (show v ∈ C.component i from ⟨_, rfl⟩)))
  exact ⟨v+b, 0,
    by rw [map_add,db,add_zero,d_proj,hw,C.mem_component.mp hx],
    by rw [map_zero,add_zero,map_add,cohomologyProjection_on hb db,cb]; abel⟩

lemma supported {p} (h : SupportedIn C.toGrading p) : SupportedIn (cohomologyGrading C) p := by
  intro i x g ne
  obtain ⟨w, hw, z, rfl⟩ := rep_degree g
  exact h hw (by rintro rfl;exact ne (classOf_zero _))

lemma tensor_support {p q r}
    (h : SupportedIn (cohomologyGrading C) p) (j : SupportedIn (cohomologyGrading D) q)
    (b : ∀ i k, p i → q k → r (i+k)) :
    SupportedIn (cohomologyGrading (tensorCx C D)) r := by
  have g := (crosses_cohomologyProjection C).tensor (crosses_cohomologyProjection D)
  exact (supported (C := tensorCx (cohomologyComplex C) (cohomologyComplex D))
      (h.tensor j b)).preimage
    g.chainCompatible.graded_co g.bij_co.1

open OAI.CategoryTheory.BigradedDG (Cochain)

lemma depth_iff {n} :
    OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle C) n ↔ SupportedIn (cohomologyGrading C)
      (fun i => n ≤ totalDegree i) := by
  constructor
  · exact fun h _ _ g ne => not_lt.mp fun l => ne (h l g)
  · exact fun h _ l _ g => not_ne_iff.mp fun ne => l.not_ge (h g ne)

lemma tensor_acyclic (C : Complex ℂ U) (h : Subsingleton (Cohomology D)) :
    Subsingleton (Cohomology (tensorCx C D)) := by
  have t : SupportedIn (cohomologyGrading (tensorCx C D)) (fun _ => False) :=
    tensor_support (p := fun _ => True) (q := fun _ => False)
      (fun _ _ _ _ => trivial) (fun _ _ _ ne => ne (h.allEq _ _))
      (fun _ _ _ => id)
  exact ⟨fun x y => proj_ext (cohomologyGrading (tensorCx C D)) fun i => by
    rw [t.mem x i id, t.mem y i id]⟩

end

end OAI.RepresentationTheory.Graded.FilteredComparison

namespace OAI.RepresentationTheory.Graded.FilteredComparison

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex Algebraic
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

variable {U V W H K K' : Type}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [AddCommGroup H] [AddCommGroup K] [AddCommGroup K']
  [Module ℂ H] [Module ℂ K] [Module ℂ K']
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {A : Complex ℂ H} {B : Complex ℂ K} {B' : Complex ℂ K'}

variable {N : Type} [Group N] {R : DilationGroup N}
  {α : RationalRep R.O U}
  {h : R.CompatibleAction C α} {s : DgAction (R.form True) B} {l : U →ₗ[ℂ] K}
  (p : s.CofreeComparison h l)

def cofreeEquiv : U ≃ₗ[ℂ] R.cofree K :=
  LinearEquiv.ofBijective _ p.cofree_bijective

lemma cofreeEquiv_read (x) (g) : evalTensor g (cofreeEquiv p x) = l (α g x) := by
  have h' (t) : evalTensor g (l.lTensor R.O t) = l (evalTensor g t) := by
    induction t <;> simp [*]
  change evalTensor _ (l.lTensor R.O (α.coact x)) = _
  rw [h', RationalRep.evalTensor_coact]

lemma cofreeEquiv_grade :
    Graded.PreservesDegree C.toGrading (R.cofreeComplex B).toGrading (cofreeEquiv p).toLinearMap :=
  (((ChainCompatible.id R.coordDG.toComplex).grade).tensor p.grade).comp h.compat.coact

lemma cofreeEquiv_equivariant :
    α.Intertwines (R.cofreeAct K) (cofreeEquiv p).toLinearMap := by
  intro g x
  apply evalTensor_ext
  intro y
  change evalTensor _ (cofreeEquiv p (α g x)) = evalTensor _ (R.cofreeAct K _ (cofreeEquiv p x))
  rw [R.cofree_read, cofreeEquiv_read, cofreeEquiv_read, RationalRep.mul]

lemma cofreeEquiv_row {ι : Type} [Fintype ι] {f : R.O} {c d : ι → R.O}
    (cop : CoproductExpansion f c d) (k : K) :
    α.OrbitExpansion ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k)) c (fun i => (cofreeEquiv p).symm
        (d i ⊗ₜ[ℂ] k)) := by
  intro g
  apply (cofreeEquiv p).injective
  have e := cofreeEquiv_equivariant p g
  change ∀ _, cofreeEquiv p _ = R.cofreeAct _ _ (cofreeEquiv p _) at e
  rw [e, LinearEquiv.apply_symm_apply, R.cofree_tmul]
  have hh : R.translate g f = _ := cop.right_orbitExpansion R.regular g
  simp [hh, TensorProduct.sum_tmul, TensorProduct.smul_tmul]

private lemma raw_error {ι : Type} [Fintype ι] {x : U} {c : ι → R.O} {w : ι → U}
    (row : α.OrbitExpansion x c w) :
    cofreeEquiv p (C.d x) - (R.cofreeComplex B).d (cofreeEquiv p x) =
      ∑ i, c i ⊗ₜ[ℂ] (l (C.d (w i)) - B.d (l (w i))) := by
  refine evalTensor_ext (fun g => ?_)
  rw [map_sub, cofreeEquiv_read, R.cofreeComplex_d_read, cofreeEquiv_read,
      show α g (C.d x) = C.d (α g x) from (h.d g x).symm,
      show α g x = _ from row g]
  simp [smul_sub, Finset.sum_sub_distrib]

private lemma error_zero (pos : R.Positive)
    {f} (hf : f ∈ R.levels.component 0) (k : K) :
    l (C.d ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k))) - B.d (l ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k))) =
      0 := by
  have eq := p.d (cofreeEquiv_row p CoproductExpansion.one k)
  rw [← R.positive_scalar pos hf]
  simp [TensorProduct.smul_tmul, eq]

lemma cofreeEquiv_slope (pos : R.Positive) {i f} (hf : f ∈ R.levels.component i) (k : K) :
    cofreeEquiv p (C.d ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k))) - (R.cofreeComplex B).d (f ⊗ₜ[ℂ] k) ∈
      belowWeight K R.coordDG.toComplex i.2 := by
  by_cases e : f = 0
  · simp [e]
  obtain ⟨n, rfl⟩ := R.within hf e
  obtain ⟨_, _, c, d, cop, data⟩ := R.cop hf
  have h' := raw_error p (cofreeEquiv_row p cop k)
  rw [LinearEquiv.apply_symm_apply] at h'
  rw [h']
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a, b, rfl, ha, hb, _⟩ := data i
  by_cases z : b = 0
  · rw [z, Nat.cast_zero, loop_zero] at hb
    rw [error_zero p pos hb k, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  exact belowWeight_tmul (A := R.coordDG.toComplex) ha (by simp only [loop_Q];omega) _

lemma coord_nonneg (R : DilationGroup N) : SupportedIn R.levels (fun i => 0 ≤ i.2) :=
  R.within.mono (by rintro _ ⟨n, rfl⟩; rw [loop_Q]; omega)

def cofreeFiltration (pos : R.Positive) : TensorFiltration R.coordDG.toComplex B C where
  tensorEquiv := cofreeEquiv p
  grade := cofreeEquiv_grade p
  slope := cofreeEquiv_slope p pos
  nonnegative_weight := coord_nonneg R

private lemma differential_defect {β : RationalRep R.O V} (j : R.CompatibleAction D β)
    {f : U →ₗ[ℂ] V} (g : α.Intertwines β f)
    (a : R.Form True) (x : U) (h : R.CompatibleAction C α) :
    f.lTensor (R.Form True) (((R.twistingCochain_tau True).cx h).d (a ⊗ₜ[ℂ] x)) -
      ((R.twistingCochain_tau True).cx j).d (a ⊗ₜ[ℂ] f x) =
      flipSign (R.form True).toGrading a ⊗ₜ[ℂ] (f (C.d x) - D.d (f x)) := by
  obtain ⟨_, _, _, _, w⟩ := α.orbitExpansion x
  rw [(R.twistingCochain_tau True).d_tmul h a w, (R.twistingCochain_tau True).d_tmul j a (w.push g)]
  simp only [map_add, map_sum, LinearMap.lTensor_tmul, TensorProduct.tmul_sub]
  abel

def twistedEquiv : R.Form True ⊗[ℂ] U ≃ₗ[ℂ] R.RegularForms True ⊗[ℂ] K :=
  ((cofreeEquiv p).lTensor (R.Form True)).trans (TensorProduct.assoc ℂ _ _ _).symm

lemma twistedEquiv_symm (a) (f) (k) :
    (twistedEquiv p).symm ((a ⊗ₜ[ℂ] f) ⊗ₜ[ℂ] k) = a ⊗ₜ[ℂ] (cofreeEquiv p).symm (f ⊗ₜ[ℂ] k) := rfl

lemma twistedEquiv_grade :
    Graded.PreservesDegree ((R.twistingCochain_tau True).cx h).toGrading
      (tensorCx (R.regularForms True) B).toGrading (twistedEquiv p).toLinearMap := by
  intro i x hx
  let a := TensorProduct.assoc ℂ (R.Form True) R.O K
  change a.symm.toLinearMap ((cofreeEquiv p).toLinearMap.lTensor (R.Form True) x) ∈ _
  refine (ChainCompatible.symm (C := tensorCx (R.regularForms True) B) (D := R.cofreeForms True B)
      (f := a) (R.assoc_cofreeForms True B).chainCompatible).grade ?_
  exact ((ChainCompatible.id (R.form True).toComplex).grade.tensor (cofreeEquiv_grade p)) hx

lemma twistedEquiv_error (a : R.Form True) (f : R.O) (k : K) :
    let t := ((a ⊗ₜ[ℂ] f) ⊗ₜ[ℂ] k)
    twistedEquiv p (((R.twistingCochain_tau True).cx h).d ((twistedEquiv p).symm t)) -
      (tensorCx (R.regularForms True) B).d t =
      (TensorProduct.assoc ℂ _ _ _).symm
        (flipSign (R.form True).toGrading a ⊗ₜ[ℂ]
          (cofreeEquiv p (C.d ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k))) - (R.cofreeComplex B).d (f ⊗ₜ[ℂ] k))) := by
  dsimp only
  apply (TensorProduct.assoc ℂ (R.Form True) R.O K).injective
  have left (z) : TensorProduct.assoc ℂ _ _ _ (twistedEquiv p z) =
      (cofreeEquiv p).toLinearMap.lTensor (R.Form True) z :=
    (TensorProduct.assoc ℂ _ _ _).apply_symm_apply _

  have assoc (t) :
      TensorProduct.assoc ℂ _ _ _ ((tensorCx (R.regularForms True) B).d t) =
        (R.cofreeForms True B).d (TensorProduct.assoc ℂ _ _ _ t) :=
    (R.assoc_cofreeForms True B).chainCompatible.d t
  rw [map_sub, left, LinearEquiv.apply_symm_apply, assoc, TensorProduct.assoc_tmul,
      twistedEquiv_symm]
  have err :=
    differential_defect (R.cofree_compatible B) (cofreeEquiv_equivariant p) a
      ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k)) h
  rw [show (cofreeEquiv p).toLinearMap ((cofreeEquiv p).symm (f ⊗ₜ[ℂ] k)) = _
      from (cofreeEquiv p).apply_symm_apply _] at err
  exact err

lemma twistedEquiv_belowWeight {i} {a : R.Form True}
    (ha : a ∈ (R.form True).component i)
    {n} {t : R.cofree K} (ht : t ∈ belowWeight K R.coordDG.toComplex n) :
    (TensorProduct.assoc ℂ _ _ _).symm (a ⊗ₜ[ℂ] t) ∈
      belowWeight K (R.regularForms True) (i.2+n) := by
  refine on_belowWeight ht (by simp) ?_ ?_
  · intro _ _ h g
    rw [TensorProduct.tmul_add, map_add]
    exact Submodule.add_mem _ h g
  · intro j hj x hx y
    rw [TensorProduct.assoc_symm_tmul]
    exact belowWeight_tmul (A := R.regularForms True) (degree_tmul ha hx)
      (by rw [Prod.snd_add];omega) y

private lemma regroup {M : Submodule ℂ U} {x y a b}
    (hx : x - a ∈ M) (hy : y - b ∈ M) : x + y - (a + b) ∈ M := by
  rw [add_sub_add_comm]
  exact Submodule.add_mem _ hx hy

lemma twistedEquiv_slope (pos : R.Positive) {i x} (hx : x ∈ (R.regularForms True).component i)
    (k : K) :
    twistedEquiv p (((R.twistingCochain_tau True).cx h).d ((twistedEquiv p).symm (x ⊗ₜ[ℂ] k))) -
      (tensorCx (R.regularForms True) B).d (x ⊗ₜ[ℂ] k) ∈ belowWeight K
        (R.regularForms True) i.2 := by
  refine on_tmul (L := (R.form True).toGrading) (M := R.levels) hx (by simp) ?_ ?_
  · intro _ _ u v
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add]
    exact regroup (M := belowWeight K (R.regularForms True) i.2) u v
  · rintro j m rfl a ha f hf
    rw [twistedEquiv_error, Prod.snd_add]
    refine twistedEquiv_belowWeight ?_ (cofreeEquiv_slope p pos hf k)
    rw [flipSign_on ha]
    exact Submodule.smul_mem _ _ ha

open CurrentAlgebra in
lemma regularForms_nonneg (pos : R.Positive) :
    SupportedIn (R.regularForms True).toGrading (fun i => 0 ≤ i.2) :=
  (positive_component pos True).tensor (coord_nonneg R) (by
    rintro _ _ ⟨d, n, rfl, _⟩ hi
    rw [Prod.snd_add, bidegree_Q]
    omega)

def twistedFiltration (pos : R.Positive) :
    TensorFiltration (R.regularForms True) B ((R.twistingCochain_tau True).cx h) where
  nonnegative_weight := regularForms_nonneg pos
  tensorEquiv := twistedEquiv p
  grade := twistedEquiv_grade p
  slope := twistedEquiv_slope p pos

end

end OAI.RepresentationTheory.Graded.FilteredComparison

namespace OAI.RepresentationTheory.Graded.DgAction.CofreeComparison

noncomputable section

set_option genInjectivity false

open FilteredComparison Function
open OAI.CategoryTheory.BigradedDG (Cochain)
open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct

variable {U V W H K K' : Type}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [AddCommGroup H] [AddCommGroup K] [AddCommGroup K']
  [Module ℂ H] [Module ℂ K] [Module ℂ K']
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {A : Complex ℂ H} {B : Complex ℂ K} {B' : Complex ℂ K'}

variable {N : Type} [Group N] {R : DilationGroup N}
  {α : RationalRep R.O U}
  {h : R.CompatibleAction C α} {s : DgAction (R.form True) B} {l : U →ₗ[ℂ] K}
  (p : s.CofreeComparison h l)

include p

omit p in
lemma cofreeComplex_depth {k : ℤ} (j : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle B) k)
    (R : DilationGroup N) :
    OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle (R.cofreeComplex B)) k := by
  rw [depth_iff] at *
  exact tensor_support (supported (C := R.coordDG.toComplex) R.within) j
    (by rintro _ _ ⟨n, rfl⟩ hi; simpa [add_delta] using hi)

lemma depth (pos : R.Positive) {k : ℤ} (j : OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle B) k) :
    OAI.CategoryTheory.BigradedDG.Morita.VanishesBelow (Cochain.bundle C) k :=
  (cofreeFiltration p pos).depth (cofreeComplex_depth j R)

lemma extend_quasiIso (pos : R.Positive)
    (ln : ChainCompatible ((R.twistingCochain_tau True).cx h) B (s.extend l)) :
    QuasiIso ((R.twistingCochain_tau True).cx h) B (s.extend l) := by

  apply ((twistedFiltration p pos).constants (R.deRhamAlgebra_quasiIso pos)).pre ln
  refine (QuasiIso.id B).congr (fun k => ?_)

  change k = s.extend l ((twistedEquiv p).symm (R.constantForms True 1 ⊗ₜ[ℂ] k))
  rw [R.constantForms_apply, one_smul, twistedEquiv_symm, extend_tmul, s.one]
  have e := cofreeEquiv_read p ((cofreeEquiv p).symm (1 ⊗ₜ[ℂ] k)) 1
  simpa using e

variable {M : Type} [Group M] {R' : DilationGroup M}
  {β : RationalRep R'.O V}
  {h₁ : R'.CompatibleAction D β} {s₁ : DgAction (R'.form True) B'} {l₁ : V →ₗ[ℂ] K'}
  {f : U →ₗ[ℂ] V} {b : K →ₗ[ℂ] K'}

lemma cofreeEquiv_square_intertwinesAlong (q : s₁.CofreeComparison h₁ l₁)
    {r : M →* N} (a : R'.DilationMap R r)
    (along : ∀ g x, f (α (r g) x) = β g (f x))
    (square : ∀ x, l₁ (f x) = b (l x)) (x) :
    cofreeEquiv q (f x) = TensorProduct.map a.reg.pull.toLinearMap b (cofreeEquiv p x) := by
  refine evalTensor_ext (fun g => ?_)
  rw [cofreeEquiv_read, ← along, square, evalTensor_map, cofreeEquiv_read]

lemma quasiIso_intertwinesAlong (q : s₁.CofreeComparison h₁ l₁)
    (pos : R.Positive) (pos' : R'.Positive)
    {r : M →* N} (a : R'.DilationMap R r) (eq : Bijective a.reg.pull)
    (along : ∀ g x, f (α (r g) x) = β g (f x))
    (square : ∀ x, l₁ (f x) = b (l x))
    (ln : ChainCompatible C D f) (cross : QuasiIso B B' b) :
    QuasiIso C D f := by

  refine (cofreeFiltration p pos).quasiIso (cofreeFiltration q pos')
    (cofreeEquiv_square_intertwinesAlong p q a along square)
    (QuasiIso.bij ?_ eq) cross ln
  exact ⟨a.pull, fun _ => map_zero a.reg.pull.toLinearMap⟩

variable {β₁ : RationalRep R.O V}
  {h' : R.CompatibleAction D β₁} {s' : DgAction (R.form True) B'}

lemma cofreeEquiv_square (q : s'.CofreeComparison h' l₁)
    (along : α.Intertwines β₁ f)
    (square : ∀ x, l₁ (f x) = b (l x)) (x) :
    cofreeEquiv q (f x) = b.lTensor R.O (cofreeEquiv p x) :=
  cofreeEquiv_square_intertwinesAlong p q (.id R) along square x

lemma quasiIso (q : s'.CofreeComparison h' l₁) (pos : R.Positive)
    (along : α.Intertwines β₁ f)
    (square : ∀ x, l₁ (f x) = b (l x))
    (ln : ChainCompatible C D f) (cross : QuasiIso B B' b) :
    QuasiIso C D f :=
  quasiIso_intertwinesAlong p q pos pos (.id R) bijective_id along square ln cross

variable {β₂ : RationalRep R.O W}
  {h₂ : R.CompatibleAction E β₂} {s₂ : DgAction (R.form True) A} {l₂ : W →ₗ[ℂ] H}
  {g : U →ₗ[ℂ] W} {c : K →ₗ[ℂ] H}

lemma pair (q : s'.CofreeComparison h' l₁) (r : s₂.CofreeComparison h₂ l₂)
    (pos : R.Positive)
    (along₁ : α.Intertwines β₁ f) (along₂ : α.Intertwines β₂ g)
    (sq₁ : ∀ x, l₁ (f x) = b (l x)) (sq₂ : ∀ x, l₂ (g x) = c (l x))
    (lk₁ : ChainCompatible C D f) (lk₂ : ChainCompatible C E g)
    (base₁ : ChainCompatible B B' b) (base₂ : ChainCompatible B A c)
    (cross : Bijective (fun x => (base₁.co x, base₂.co x))) :
    Bijective (fun x => (lk₁.co x, lk₂.co x)) :=
  pair_transfer (cofreeFiltration q pos) (cofreeFiltration r pos) (cofreeFiltration p pos)
    (cofreeEquiv_square p q along₁ sq₁) (cofreeEquiv_square p r along₂ sq₂)
    lk₁ lk₂ base₁ base₂ cross

end

end OAI.RepresentationTheory.Graded.DgAction.CofreeComparison
