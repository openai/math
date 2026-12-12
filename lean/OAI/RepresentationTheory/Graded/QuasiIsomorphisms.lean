import OAI.CategoryTheory.DGCat.Basic
import OAI.RepresentationTheory.Graded.AlgebraGenerators

/-!
Criteria for quasi-isomorphisms and short exact sequences of graded complexes.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.DGCat

def scalarDG : DGAlgebra ℂ ℂ where
  toComplex := TensorUnit.scalarComplex.cx
  one_mem := TensorUnit.mem_degree_zero _
  mul_mem := TensorUnit.mul.deg
  leibniz := TensorUnit.mul.diff

theorem scalarDG_degree (z : ℂ) : z ∈ scalarDG.component 0 :=
  TensorUnit.mem_degree_zero z

@[simp] theorem scalarDG_d (z : ℂ) : scalarDG.d z = 0 := rfl

theorem scalarDG_vanishes {i : Degree} {z : ℂ} (hi : i ≠ 0) (hz : z ∈ scalarDG.component i) :
    z = 0 :=
  TensorUnit.eq_zero_of_degree_ne_zero hi hz

theorem scalarDG_super : (underlyingGrading scalarDG).Supercommutative := by
  intro i j x y hx hy
  by_cases hi : i = 0
  · subst i; simp [mul_comm]
  · rw [scalarDG_vanishes hi hx]; simp

theorem scalarDG_map {A : Type} [Ring A] [_root_.Algebra ℂ A] (D : DGAlgebra ℂ A) :
    IsDGMap scalarDG D (Algebra.ofId ℂ A) := by
  apply IsDGMap.of_chainCompatible
  constructor
  · intro i x hx
    by_cases hi : i = 0
    · subst i; exact (underlyingGrading D).scalar x
    · rw [scalarDG_vanishes hi hx, map_zero]
      exact Submodule.zero_mem _
  · intro x
    rw [scalarDG_d, map_zero]
    exact ((derives_d D).scalar x).symm

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open Function
variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

structure QuasiIso (C : Complex ℂ U) (D : Complex ℂ V) (f : U →ₗ[ℂ] V) : Prop where
  chainCompatible : ChainCompatible C D f
  quasi : chainCompatible.map.QuasiIso

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}

namespace QuasiIso

theorem congr {f' : U →ₗ[ℂ] V} (h : QuasiIso C D f) (hh : ∀ x, f x = f' x) :
    QuasiIso C D f' := by rw [← LinearMap.ext hh]; exact h

theorem of_co (h : ChainCompatible C D f) (e : Bijective h.co) : QuasiIso C D f :=
  ⟨h, h.quasi_iff.mpr e⟩

theorem bij_co (h : QuasiIso C D f) : Bijective h.chainCompatible.co :=
  h.chainCompatible.quasi_iff.mp h.quasi

theorem id (C : Complex ℂ U) : QuasiIso C C LinearMap.id :=
  ⟨ChainCompatible.id C, CochainMap.quasiIso_id C⟩

theorem comp (hg : QuasiIso D E g) (hf : QuasiIso C D f) :
    QuasiIso C E (g ∘ₗ f) :=
  of_co (hg.chainCompatible.comp hf.chainCompatible) (by
    rw [funext (show ∀ x, (hg.chainCompatible.comp hf.chainCompatible).co x =
          (hg.chainCompatible.co ∘ hf.chainCompatible.co) x from
      ChainCompatible.co_comp _ _)]
    exact hg.bij_co.comp hf.bij_co)

theorem pre (hf : QuasiIso C D f) (hg : ChainCompatible D E g) (h : QuasiIso C E (g ∘ₗ f)) :
    QuasiIso D E g := by
  refine of_co hg ((hf.bij_co.of_comp_iff _).mp ?_)
  rw [← funext (show ∀ x, (hg.comp hf.chainCompatible).co x = (hg.co ∘ hf.chainCompatible.co) x from
    ChainCompatible.co_comp _ _)]
  exact h.bij_co

theorem post (hg : QuasiIso D E g) (hf : ChainCompatible C D f) (h : QuasiIso C E (g ∘ₗ f)) :
    QuasiIso C D f := by
  refine of_co hf ((hg.bij_co.of_comp_iff' _).mp ?_)
  rw [← funext (show ∀ x, (hg.chainCompatible.comp hf).co x = (hg.chainCompatible.co ∘ hf.co) x from
    ChainCompatible.co_comp _ _)]
  exact h.bij_co

open OAI.CategoryTheory.BigradedDG in
theorem tensor {T : Type} [AddCommGroup T] [Module ℂ T] {F : Complex ℂ T}
    {k : W →ₗ[ℂ] T} (hf : QuasiIso C D f) (hk : QuasiIso E F k) :
    QuasiIso (tensorCx C E) (tensorCx D F) (TensorProduct.map f k) := by
  have h :=
    @Tensor.quasi (Cochain.bundle C) (Cochain.bundle D) (Cochain.bundle E) (Cochain.bundle F)
    _ _ hf.quasi hk.quasi
  exact ⟨hf.chainCompatible.tensor hk.chainCompatible, h⟩

end QuasiIso

variable {L : Grading ℂ U} {M : Grading ℂ V} {i : Degree}

theorem Shift.proj {k : Degree} (h : Shift L M k f) (i : Degree) (x : U) :
    f (L.proj i x) = M.proj (i+k) (f x) := by
  induction x using L.induction with
  | A => simp [*]
  | H j x hx =>
    by_cases e : i = j
    · subst j; rw [L.mem_component.mp hx, M.mem_component.mp (h hx)]
    · rw [L.proj_eq_zero_of_ne e hx, map_zero, M.proj_eq_zero_of_ne (by simpa using e) (h hx)]

theorem d_proj (C : Complex ℂ U) (i : Degree) (x : U) :
    C.d (C.proj i x) = C.proj (i+step) (C.d x) :=
  Shift.proj C.d_mem i x

theorem finite_proj (L : Grading ℂ U) (x : U) :
    ∃ s : Finset Degree, ∀ t : Finset Degree, s ⊆ t → ∑ i ∈ t, L.proj i x = x := by
  induction x using L.induction with
  | A x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun v hv => by
      obtain ⟨a, b⟩ := Finset.union_subset_iff.mp hv
      simp [Finset.sum_add_distrib, hs v a, ht v b]⟩
  | H i x hx =>
    exact ⟨{i}, fun t ht => (Finset.sum_eq_single_of_mem i
      (ht (Finset.mem_singleton_self i)) (fun _ _ h => L.proj_eq_zero_of_ne h hx)).trans
      (L.mem_component.mp hx)⟩

theorem proj_ext (L : Grading ℂ U) {x y : U}
    (h : ∀ i, L.proj i x = L.proj i y) : x = y := by
  obtain ⟨s, hs⟩ := finite_proj L (x-y)
  rw [← sub_eq_zero, ← hs s le_rfl]
  simp [h]

theorem PreservesDegree.injective (h : Graded.PreservesDegree L M f)
    (hi : ∀ i, ∀ x ∈ L.component i, f x = 0 → x = 0) : Injective f := by
  rw [injective_iff_map_eq_zero f]
  intro x hx
  refine proj_ext L fun i => ?_
  rw [map_zero]
  exact hi i _ ⟨_, rfl⟩ (by rw [h.proj, hx, map_zero])

def ConeExact (C : Complex ℂ U) (D : Complex ℂ V) (f : U →ₗ[ℂ] V) (i : Degree) : Prop :=
  ∀ ⦃x y⦄, x ∈ C.component (i+step) → y ∈ D.component i → C.d x = 0 → f x = D.d y →
    ∃ a b, C.d a = x ∧ f a + D.d b = y

theorem ConeExact.geometry (h : ConeExact C D f i) (l : ChainCompatible C D f)
    {x : U} {y : V} (hx : x ∈ C.component (i+step)) (hy : y ∈ D.component i)
    (dz : C.d x = 0) (e : f x = D.d y) :
    ∃ a ∈ C.component i, ∃ b ∈ D.component (i-step), C.d a = x ∧ f a + D.d b = y := by
  obtain ⟨a, b, rfl, rfl⟩ := h hx hy dz e
  refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, by rw [d_proj, C.mem_component.mp hx], ?_⟩
  rw [l.grade.proj, d_proj, sub_add_cancel, ← map_add, D.mem_component.mp hy]

namespace QuasiIso

theorem fill (h : QuasiIso C D f)
    {x : U} {y : V} (hx : C.d x = 0) (e : f x = D.d y) :
    ∃ a b, C.d a = x ∧ f a + D.d b = y := by
  have z : classOf C x hx = 0 := h.bij_co.1 (by
    rw [map_zero, h.chainCompatible.co_classOf, classOf_eq_zero]; exact ⟨y, e.symm⟩)
  obtain ⟨w, rfl⟩ := (classOf_eq_zero hx).mp z
  have hz : D.d (y - f w) = 0 := by rw [map_sub,← h.chainCompatible.d,e,sub_self]
  obtain ⟨v, hv⟩ := h.bij_co.2 (classOf D _ hz)
  obtain ⟨u, hu, rfl⟩ := rep v
  rw [h.chainCompatible.co_classOf, eq_comm, classOf_eq] at hv
  obtain ⟨b, hb⟩ := hv
  exact ⟨w+u,b,by rw [map_add,hu,add_zero],
    by rw [map_add,hb]; abel⟩

theorem coneExact (h : QuasiIso C D f) (i : Degree) : ConeExact C D f i :=
  fun _ _ _ _ => h.fill

theorem of_coneExact (h : ChainCompatible C D f) (hf : ∀ i, ConeExact C D f i) :
    QuasiIso C D f := by
  refine of_co h ⟨h.graded_co.injective ?_, ?_⟩
  · intro i v hv e
    obtain ⟨x, hx, z, rfl⟩ := rep_degree hv
    rw [h.co_classOf, classOf_eq_zero] at e
    obtain ⟨y, hy⟩ := e
    obtain ⟨a, b, ha, _⟩ := hf (i-step) (by rwa [sub_add_cancel])
      ⟨y, rfl⟩ z (by rw [d_proj, hy, sub_add_cancel, ← h.grade.proj, C.mem_component.mp hx])
    exact (classOf_eq_zero z).mpr ⟨a, ha⟩
  · intro v
    change v ∈ h.co.range
    induction v using (cohomologyGrading D).induction with
    | A => exact Submodule.add_mem _ ‹_› ‹_›
    | H i v hv =>
      obtain ⟨y, hy, z, rfl⟩ := rep_degree hv
      obtain ⟨a, b, ha, hb⟩ := hf i (Submodule.zero_mem _) hy (map_zero _) (by rw [z, map_zero])
      exact ⟨classOf C a ha, by rw [h.co_classOf, eq_comm, classOf_eq]; exact ⟨b, by rw [← hb]; abel⟩⟩

theorem bij (h : ChainCompatible C D f) (hf : Bijective f) : QuasiIso C D f :=
  of_coneExact h (fun _ _ y _ _ _ e => by
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨x,0,hf.1 ((h.d x).trans e.symm),by simp⟩)

end QuasiIso

theorem quasiIso_unit (C : Complex ℂ U) :
    QuasiIso C (tensorCx scalarDG.toComplex C) (TensorProduct.mk ℂ ℂ U 1) := by
  refine QuasiIso.bij ⟨?_, ?_⟩ (TensorProduct.lid ℂ U).symm.bijective
  · intro i x hx
    rw [← zero_add i]; exact degree_tmul (scalarDG_degree 1) hx
  · intro x
    change 1 ⊗ₜ[ℂ] C.d x = (tensorCx scalarDG.toComplex C).d (1 ⊗ₜ[ℂ] x)
    rw [tensor_d, scalarDG_d, flipSign_on (scalarDG_degree 1)]
    simp

end

end OAI.RepresentationTheory.Graded

/-! Short exact sequence dimension shift. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable
    {U' V' W' : Type}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
    {C' : Complex ℂ U'} {D' : Complex ℂ V'} {E' : Complex ℂ W'}

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {f' : U' →ₗ[ℂ] V'} {g' : V' →ₗ[ℂ] W'}
    {a : U' →ₗ[ℂ] U} {b : V' →ₗ[ℂ] V} {c : W' →ₗ[ℂ] W}

/-- Short exact sequence. -/
structure ShortExact (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : Prop where
  inj : Function.Injective f
  zero (x) : g (f x) = 0
  lift ⦃y⦄ : g y = 0 → ∃ x, f x = y
  surj : Function.Surjective g

theorem ShortExact.exact (h : ShortExact f g) : Function.Exact f g :=
  fun _ => ⟨fun e => h.lift e, by rintro ⟨x, rfl⟩; exact h.zero _⟩

theorem ShortExact.quot (h : Function.Injective f) :
    ShortExact f f.range.mkQ :=
  ⟨h,fun _ => by simp,
    fun _ e => (Submodule.Quotient.mk_eq_zero _).mp e,
    f.range.mkQ_surjective⟩

theorem ShortExact.split (h : ShortExact f g) :
    ∃ r : V →ₗ[ℂ] U, ∃ s : W →ₗ[ℂ] V,
      (∀ x, r (f x) = x) ∧ (∀ z, g (s z) = z) ∧
      ∀ y, f (r y) + s (g y) = y := by
  obtain ⟨s, e⟩ := g.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surj)
  obtain ⟨r, d⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  have he (z) : g (s z) = z := LinearMap.congr_fun e z
  have hd (x) : r (f x) = x := LinearMap.congr_fun d x
  refine ⟨r - r ∘ₗ s ∘ₗ g, s, fun x => by simp [hd, h.zero], he, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.lift (y := y - s (g y)) (by simp [he])
  simp [← map_sub, ← hx, hd]
  rw [hx, sub_add_cancel]

theorem ShortExact.lTensor (h : ShortExact f g)
    (X : Type) [AddCommGroup X] [Module ℂ X] :
    ShortExact (f.lTensor X) (g.lTensor X) := by
  obtain ⟨r, s, d, e, u⟩ := h.split
  have a : Function.LeftInverse (r.lTensor X) (f.lTensor X) := by
    intro x; induction x <;> simp [*]
  have b : Function.RightInverse (s.lTensor X) (g.lTensor X) := by
    intro z; induction z <;> simp [*]
  have t (y) : f.lTensor X (r.lTensor X y) + s.lTensor X (g.lTensor X y) = y := by
    induction y with
    | add _ _ ih ih' =>
      simp only [map_add]
      rw [add_add_add_comm, ih, ih']
    | tmul => simp [← TensorProduct.tmul_add,u]
  exact ⟨a.injective,
    fun x => by induction x <;> simp [*,h.zero],
    fun y ey => ⟨r.lTensor X y, by simpa [ey] using t y⟩,
    b.surjective⟩

structure ShortExactComplex (C : Complex ℂ U) (D : Complex ℂ V) (E : Complex ℂ W)
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : Prop extends ShortExact f g where
  left : ChainCompatible C D f
  right : ChainCompatible D E g

theorem ShortExactComplex.quot (h : ChainCompatible C D f) (hi : Function.Injective f) :
    ShortExactComplex C D h.range.quot f f.range.mkQ :=
  ⟨ShortExact.quot hi, h, h.range.out⟩

variable {i : Degree}

theorem ConeExact.drop
    (h' : ShortExactComplex C' D' E' f' g') (h : ShortExactComplex C D E f g)
    (l : ChainCompatible D' D b)
    (ab : ∀ x, b (f' x) = f (a x))
    (bc : ∀ y, c (g' y) = g (b y))
    (hb : ConeExact D' D b i) (hc : ConeExact E' E c (i-step)) :
    ConeExact C' C a i := by
  intro x y hx hy dx ex
  obtain ⟨u, hu, v, hv, du, e⟩ := hb.geometry l (h'.left.grade hx) (h.left.grade hy)
    (by rw [← h'.left.d, dx, map_zero]) (by rw [ab, ex, h.left.d])
  have dgu : E'.d (g' u) = 0 := by rw [← h'.right.d,du,h'.zero]
  have cgu : c (g' u) = E.d (-(g v)) := by
    rw [bc, map_neg, ← h.right.d, eq_neg_iff_add_eq_zero, ← map_add, e, h.zero]
  obtain ⟨w, t, dw, cw⟩ := hc
    (by rw [sub_add_cancel]; exact h'.right.grade hu)
    (Submodule.neg_mem _ (h.right.grade hv)) dgu cgu
  obtain ⟨p, rfl⟩ := h'.surj w
  obtain ⟨q, rfl⟩ := h.surj t
  obtain ⟨s, hs⟩ := h'.lift (y := u - D'.d p)
    (by rw [map_sub, h'.right.d, dw, sub_self])
  obtain ⟨r, hr⟩ := h.lift (y := v + (b p + D.d q))
    (by rw [map_add, map_add, h.right.d, ← bc, cw, add_neg_cancel])
  refine ⟨s, r, h'.inj ?_, h.inj ?_⟩
  · rw [h'.left.d, hs, map_sub, D'.d_sq, sub_zero, du]
  · rw [map_add, ← ab, hs, h.left.d, hr, map_add, map_add, D.d_sq, map_sub, l.d, ← e]
    abel

end

end OAI.RepresentationTheory.Graded
