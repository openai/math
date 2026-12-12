module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms.Filtration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Comparison for filtered logarithmic cohomology

Descending induction and derived base change reduce split injectivity to a
determinant argument on closed fibers. Equality of the resulting submodules
can then be tested on projector matrices in a frame.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms

/-! ## Linear algebra -/

section

variable {A B : Type} [CommRing A] [CommRing B]
  {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

def split (f : M →ₗ[A] N) : Prop :=
  ∃ g : N →ₗ[A] M, g ∘ₗ f = LinearMap.id

lemma split.flat {f : M →ₗ[A] N} (h : split f)
    [Module.Free A N] : Module.Flat A M := by
  obtain ⟨g,hg⟩ := h
  have := Module.Projective.of_split f g hg
  infer_instance

/-! ### Criterion by testing at maximal ideals -/

def splits (f : M →ₗ[A] N) : Ideal A where
  carrier := {r | ∃ g : N →ₗ[A] M, g ∘ₗ f = r • LinearMap.id}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g+h, by rw [LinearMap.add_comp, hg, hh, add_smul]⟩
  smul_mem' := by
    rintro a _ ⟨g,hg⟩
    exact ⟨a • g, by rw [LinearMap.smul_comp, hg, smul_assoc]⟩

lemma split_of_good (f : M →ₗ[A] N)
    (good : ∀ (I : Ideal A) [I.IsMaximal], ¬ splits f ≤ I) : split f := by
  have h : splits f = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _ hn
    exact good I h
  obtain ⟨g,hg⟩ := (show (1 : A) ∈ splits f by simp [h])
  exact ⟨g, by rwa [one_smul] at hg⟩

open Polynomial

lemma splits_not_le {I : Ideal A} [I.IsMaximal]
    [Module.Finite A M]
    (f : M →ₗ[A] N) (g : N →ₗ[A] M)
    (err : ∀ x, x - g (f x) ∈ I • (⊤ : Submodule A M)) :
    ¬ splits f ≤ I := by
  intro bad
  let e : Module.End A M := LinearMap.id - g ∘ₗ f
  have he : e.range ≤ I • (⊤ : Submodule A M) := by
    rintro _ ⟨x,rfl⟩
    exact err x
  obtain ⟨p,hp,_,cp,zp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      A e I he
  have ev : p.eval 1 - 1 ∈ I := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree]
    simp only [one_pow, mul_one, add_sub_cancel_right]
    refine I.sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Ideal.pow_le_self (by omega) (cp i)
  have div : X - C (1 : A) ∣ p - C (p.eval 1) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q,eq⟩ := div
  rw [mul_comm] at eq
  have e' := congrArg (aeval e) eq
  rw [map_sub, zp, aeval_C, map_mul, map_sub, aeval_X, aeval_C, map_one] at e'
  have egf : e - 1 = -(g ∘ₗ f) := by
    exact sub_sub_cancel_left _ _
  rw [egf, mul_neg, zero_sub, neg_inj] at e'
  have good : p.eval 1 ∈ splits f := ⟨(aeval e q) ∘ₗ g, e'.symm⟩
  apply Ideal.IsMaximal.ne_top (by infer_instance : I.IsMaximal)
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  simpa using I.sub_mem (bad good) ev

open TensorProduct
attribute [local instance] Ideal.Quotient.field

lemma splits_test {I : Ideal A} [I.IsMaximal]
    {M' N' : Type} [AddCommGroup M'] [Module (A ⧸ I) M']
    [AddCommGroup N'] [Module (A ⧸ I) N']
    [Module.Finite A M] [Module.Free A N]
    (f : M →ₗ[A] N) (f' : M' →ₗ[A ⧸ I] N')
    {u : M → M'} (bu : IsBC (Ideal.Quotient.mk I) u)
    {v : N → N'} (bv : IsBC (Ideal.Quotient.mk I) v)
    (sq : ∀ x, v (f x) = f' (u x))
    (inj : Function.Injective f') :
    ¬ splits f ≤ I := by
  obtain ⟨g',hg'⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let a := g'.comp bv.linearMap
  let b := Module.Free.chooseBasis A N
  choose w hw using fun i => bu.surjective Ideal.Quotient.mk_surjective (a (b i))
  let g := b.constr A w
  have lift : bu.linearMap.comp g = a := b.ext fun i => by simpa [g] using hw i
  refine splits_not_le f g fun x => ?_
  have z : u (x - g (f x)) = 0 := by
    change bu.linearMap _ = 0
    rw [map_sub, ← LinearMap.comp_apply, lift, sub_eq_zero]
    change u x = g' (v (f x))
    rw [sq, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  change IsBC (algebraMap A (A ⧸ I)) u at bu
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (quotTensorEquivQuotSMul M I).symm.injective
  apply bu.equiv.injective
  rw [map_zero, map_zero, quotTensorEquivQuotSMul_symm_mk, bu.equiv_apply, z]

/-! ### Split after BC -/

variable {t : A →+* B}
  {M' N' : Type} [AddCommGroup M'] [Module B M']
  [AddCommGroup N'] [Module B N']

lemma split.bc {f : M →ₗ[A] N} (h : split f) {f' : M' →ₗ[B] N'}
    {u : M → M'} (bu : IsBC t u) {v : N → N'} (bv : IsBC t v)
    (sq : ∀ x, v (f x) = f' (u x)) :
    split f' := by
  obtain ⟨g,hg⟩ := h
  refine ⟨bv.lift (bu.linearMap.comp g), bu.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, ← sq, IsBC.lift_apply]
  exact congrArg u (DFunLike.congr_fun hg x)

/-! ### Comparing projectors through their ranges -/

-- SpanMap.range with ring coefficients, as in Coh.
lemma span_range (f : M →ₗ[A] N) (f' : M' →ₗ[B] N')
    {u : M → M'} (bu : IsBC t u)
    (v : N →ₛₗ[t] N')
    (sq : ∀ x, f' (u x) = v (f x)) :
    f.range.spanMap v = f'.range := by
  have bc : IsBC t bu.linearMap := bu
  rw [← Submodule.map_top,
    Submodule.spanMap_map (f := bu.linearMap) sq, bc.spanMap_top, Submodule.map_top]

lemma preimage_range {v : N →ₛₗ[t] N'} (bv : IsBC t v)
    (inj : Function.Injective v)
    (f : M →ₗ[A] N) (g : N →ₗ[A] M)
    (hfg : ∀ x, f (g (f x)) = f x) :
    (f.range.spanMap v).comap v = f.range := by
  let e := bv.lift (v.comp (f ∘ₗ g))
  have ev (x) : e (v x) = v (f (g x)) := bv.lift_apply _ _
  have ker : f.range.spanMap v ≤ (e - .id).ker := by
    rw [Submodule.spanMap_le_iff_le_comap]
    rintro _ ⟨x,rfl⟩
    change e (v (f x)) - _ = 0
    rw [ev, hfg, LinearMap.id_apply, sub_self]
  ext x
  refine ⟨fun hx => ⟨g x, inj ?_⟩, fun hx => Submodule.mem_spanMap_of_mem v hx⟩
  rw [← ev]
  exact sub_eq_zero.mp (ker (show v x ∈ _ from hx))

-- Coefficient vectors.
variable {n : Type} [Fintype n]

lemma vecBC (t : A →+* B) : IsBC t (fun v : n → A => t ∘ v) :=
  IsBC.pi fun _ => IsBC.ringHom t

lemma coords {u : M → M'} (bu : IsBC t u)
    (b : Module.Basis n A M) (x) :
    (bu.basis b).equivFun (u x) = t ∘ b.equivFun x := by
  apply (bu.basis b).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  change bu.linearMap x = _
  conv_lhs => rw [← b.sum_equivFun x]
  simp only [map_sum, LinearMap.map_smulₛₗ, IsBC.linearMap_apply, IsBC.basis_apply,
    Function.comp_apply]

lemma span_matrix (t : A →+* B) (P : Matrix n n A) :
    P.mulVecLin.range.spanMap (vecBC t).linearMap =
      (P.map t).mulVecLin.range :=
  span_range _ _ (vecBC t) _ fun x =>
    funext fun i => (t.map_mulVec P x i).symm

end

open AlgebraicGeometry CategoryTheory
open Geo OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Marked OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts LogRecipe MarkedSpread

variable {A B n : Type} [CommRing A] [CommRing B] {i : ℤ}

attribute [local implicit_reducible] SnPair.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible]
  Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

/-! ## Criterion for Layers -/

variable (X : Cell (SNC A))

lemma square (t : A →+* B) (p i : ℤ) (x : FH X p i) :
    (base X t).H i (inc X p i x) =
      inc (outer X t) p i ((filteredBase X t p).H i x) := by
  refine Cx.square_H_apply (show
    (base X t).comp (X.cohNat (Loginc A p)) =
      ((outer X t).cohNat (Loginc B p)).comp (filteredBase X t p) from ?_) x
  rw [base, filteredBase, Cell.cohAlong_pre, Cell.cohAlong_post]
  exact congrArg _ (logsMap_base (DiffSpace.incF p) t)

section

variable [LogFam.EvalFacts]

lemma bc_step [IsRegularRing A] [IsRegularRing B]
    (t : A →+* B) (p i : ℤ)
    (flat : ∀ j, i < j → Module.Flat A (FH X p j)) :
    IsBC t ((filteredBase X t p).H i) :=
  (X.rbc_cohAlong _ _ (fun _ => rbc_app _ t (.cut p))).isBC i (.inr flat)

omit [LogFam.EvalFacts] in
lemma flat_splitting (u : Uniform X) (p i : ℤ)
    (h : split (inc X p i)) : Module.Flat A (FH X p i) := by
  have := u.free i
  exact h.flat

lemma of_split [IsRegularRing A] (u : Uniform X) (h : ∀ p i, split (inc X p i)) :
    Layers X where
  regular := inferInstance
  uniform := u
  split := h
  bc t p i := bc_step X t p i fun j _ => flat_splitting X u p j (h p j)
  square t p i := square X t p i

lemma layers_bc [IsRegularRing B]
    (h : Layers X) (t : A →+* B) : Layers (outer X t) := by
  have := h.regular
  refine of_split _ (h.uniform.free.outer t).uniform ?_
  intro p i
  exact split.bc (h.split p i) (h.bc t p i) (h.uniform.bc t i) (h.square t p i)

/-! ## Establishing Layers over the original base -/

attribute [local instance] Ideal.Quotient.field

variable [Geo.Mixed]

lemma layers_aux {K : Type} [Field K] [Algebra K A] [Algebra.FiniteType K A]
    [IsRegularRing A]
    (s : K →+* ℂ) (u : Uniform X) : Layers X := by
  refine of_split _ u fun p i => ?_
  have fin : (X.coh (LogF A p)).IsHFinite A :=
    Cell.isHFinite_coh _ X (fun _ => finite_app _ (.cut p))
  obtain ⟨m,hm⟩ := fin.above
  -- As in V.Coh.
  induction i using (measure fun i => (m+1-i).toNat).wf.induction with
  | h i ih =>
    by_cases hi : m < i
    · have : Subsingleton (FH X p i) := hm i hi
      exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim ..⟩
    have flat (j) (hj : i < j) : Module.Flat A (FH X p j) :=
      flat_splitting _ u p j (ih _ (show (m+1-j).toNat < (m+1-i).toNat by omega))
    have : Module.Finite A (FH X p i) := fin.finite i
    have := u.free i
    apply split_of_good
    intro I _
    let t := Ideal.Quotient.mk I
    refine splits_test _ (inc (outer X t) p i) (bc_step _ t p i flat)
      (u.bc t i) (square X t p i) ?_
    let := s.toAlgebra
    have : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K _
    let σ : A ⧸ I →ₐ[K] ℂ := IsAlgClosed.lift
    exact (outer X t).injective_cohNat_Loginc σ.toRingHom i p

lemma layers (W : MarkedSpread) (X : Cell (SNC W.A)) : Uniform X → Layers X := by
  -- Also regularForBC
  have : IsRegularRing W.A := IsRegularRing.of_smooth W.E W.A
  exact layers_aux X (algebraMap W.E ℂ)

end

/-! ## Comparing in coordinates -/

section

variable [Fintype n] (b : Module.Basis n A (LH X i)) (p : ℤ)

abbrev columns : FH X p i →ₗ[A] (n → A) :=
  b.equivFun.toLinearMap ∘ₗ inc X p i

lemma reads_iff (M : Matrix n n A) :
    RealizesFiltration X b p M ↔ (columns X b p).range = M.mulVecLin.range :=
  Iff.rfl

variable [IsRegularRing B] (h : Layers X) (t : A →+* B)

lemma reads_bc_iff (M : Matrix n n A) :
    RealizesFiltration (outer X t) ((h.uniform.bc t i).basis b) p (M.map t) ↔
      (columns X b p).range.spanMap (vecBC t).linearMap =
        M.mulVecLin.range.spanMap (vecBC t).linearMap := by
  rw [reads_iff, span_matrix]
  rw [span_range _ (columns (outer X t) ((h.uniform.bc t i).basis b) p) (h.bc t p i)]
  intro x
  exact (congrArg _ (h.square t p i x).symm).trans
    (coords (h.uniform.bc t i) b _)

lemma reads_bc (M : Matrix n n A) (r : RealizesFiltration X b p M) :
    RealizesFiltration (outer X t) ((h.uniform.bc t i).basis b) p (M.map t) := by
  rw [reads_bc_iff _ _ _ h, (reads_iff ..).mp r]

open Matrix in
lemma of_reads_bc (inj : Function.Injective t)
    (M : Matrix n n A) (idem : IsIdempotentElem M)
    (r : RealizesFiltration (outer X t) ((h.uniform.bc t i).basis b) p (M.map t)) :
    RealizesFiltration X b p M := by
  rw [reads_bc_iff _ _ _ h] at r
  let v := (vecBC (n := n) t).linearMap
  have iv : Function.Injective v :=
    fun _ _ e => funext fun i => inj (congrFun e i)
  have bv : IsBC t v := vecBC t
  obtain ⟨g,hg⟩ := h.split p i
  rw [reads_iff,
    ← preimage_range bv iv (columns X b p) (g ∘ₗ b.equivFun.symm.toLinearMap), r]
  · refine preimage_range bv iv M.mulVecLin LinearMap.id ?_
    intro x
    change M *ᵥ M *ᵥ x = _
    rw [mulVec_mulVec, idem.eq]
    rfl
  · intro x
    apply congrArg (columns X b p)
    change g (b.equivFun.symm (b.equivFun _)) = x
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hg x

end

section

/-! ## Reading on the fiber -/

variable [Geo.Mixed]

lemma fiber_FD (Y : Cell (SNC ℂ)) (Z : Cell (SchFT ℂ))
    (c : inside Y ⟶ Z)
    (hc : Function.Injective (Cell.pullD i c))
    (p : ℤ) (z) (x) (e : Cell.pullD i c z = Y.fromLog i x) :
    z ∈ Z.FD i p ↔ ∃ y, inc Y p i y = x := by
  -- absolute calibration
  change _ ↔ ∃ y, (Y.cohNat (Loginc ℂ p)).H i y = x
  rw [← Cell.fromLog_mem_FD _ (.id ℂ), ← e]
  refine ⟨Cell.pullD_mem_FD _, fun hz => ?_⟩
  have h : Cell.pullD i c z ∈ (Z.FD i p).map (Cell.pullD i c) := by
    rw [Cell.map_FD_pullD (.id ℂ)]
    exact ⟨⟨_,rfl⟩, hz⟩
  obtain ⟨_,hw,he⟩ := h
  exact hc he ▸ hw

variable [Fintype n]

lemma fiber_range (Y : Cell (SNC ℂ)) (Z : Cell (SchFT ℂ))
    (c : inside Y ⟶ Z)
    (hc : Function.Injective (Cell.pullD i c))
    (b : Module.Basis n ℂ (LH Y i))
    (r : Z.Frames (.id ℂ) i n)
    (e : ∀ j, Cell.pullD i c (r.d j) = Y.fromLog i (b j))
    (p : ℤ) :
    r.FD p = (columns Y b p).range := by
  ext v
  rw [Cell.Frames.mem_FD]
  have E (w) : Cell.pullD i c (r.d.equivFun.symm w) =
      Y.fromLog i (b.equivFun.symm w) := by
    simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, e]
  rw [fiber_FD Y Z c hc p _ _ (E v)]
  exact exists_congr fun y => b.equivFun.eq_symm_apply

variable [LogFam.EvalFacts] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed] [DecidableEq n]

lemma reads {W : MarkedSpread} {Z : Cell (SchFT W.A)}
    (m : SpreadFrame W Z i n)
    (X : Cell (SNC W.A)) (u : Uniform X) (f : inside X ⟶ Z)
    (b : Module.Basis n W.A (LH X i))
    (shows : m.frame.Shows f (fun j => restrictClass X (b j)))
    (p : ℤ) (M : Matrix n n W.A) (idem : IsIdempotentElem M)
    (x : Fiber Z (W.pointAt W.origin).toRingHom)
    (correct :
      ((m.atFiber (.id ℂ) x W.origin rfl).arch ⊤).FdR id p =
      LinearMap.range (M.map (W.pointAt W.origin)).mulVecLin) :
    RealizesFiltration X b p M := by
  let t := (W.pointAt W.origin).toRingHom
  have ti : Function.Injective t := by
    unfold t
    rw [pointAt_origin]
    exact Subtype.val_injective
  refine of_reads_bc _ _ _ (layers W X u) t ti M idem ?_
  let y := fiber X t
  let r := m.atFiber (.id ℂ) x W.origin rfl
  rw [Cell.Frames.arch_FdR, Groups.vecSpan_id] at correct
  rw [reads_iff]
  refine Eq.trans (b := r.FD p) (Eq.symm ?_) correct
  refine fiber_range _ _ (y.map x f) (shows.computes (.id ℂ) x y).injective _ _ ?_ _
  intro j
  rw [IsBC.basis_apply]
  exact (shows.eqn (.id ℂ) x y j).trans (eval_log X t _)

end

public theorem FilteredComparison.of_prerequisites [Geo.Mixed] [LogFam.EvalFacts] [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed] :
    FilteredComparison where
  layers := LogForms.layers
  reads := LogForms.reads
  persists X h t := ⟨layers_bc X h t, fun b p => reads_bc X b p h t⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms
