module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.Tactic.Ring

/-!
# Smooth along a central ideal

An infinitesimal Jacobi criterion in the language of
solving lifting problems with coefficients annihilated by the ideal.
Applied to constructing lifts of smooth algebras.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift

universe u
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- Every thickening annihilated by I (i.e. with preimage
of I multiplying the kernel ideal to zero)
has a section. -/
@[expose] public def CentralTest (R : Type u) [CommRing R] {B : Type u} [CommRing B] [Algebra R B]
    (I : Ideal B) : Prop :=
  ∀ {C : Type u} [CommRing C] [Algebra R C] (q : C →ₐ[R] B),
    Function.Surjective q →
    (∀ x y, q x ∈ I → q y = 0 → x * y = 0) →
    ∃ g : B →ₐ[R] C, ∀ b, q (g b) = b

open Polynomial in
lemma inverse_mult {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (f : Module.End R M) (I : Ideal R) (hf : LinearMap.range f ≤ I • ⊤) :
    ∃ (s : R) (u : Module.End R M), s - 1 ∈ I ∧ ∀ x, u (x - f x) = s • x := by
  obtain ⟨p, hm, -, hc, hp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R f I hf
  have hv : X - C 1 ∣ p - C (p.eval 1) := dvd_iff_isRoot.mpr (by simp [IsRoot.def])
  obtain ⟨q, hq⟩ := hv
  refine ⟨p.eval 1, aeval f q, ?_, fun x => ?_⟩
  · rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree,
      one_pow, one_mul, add_sub_cancel_right]
    refine I.sum_mem fun i hi => ?_
    rw [one_pow, mul_one]
    exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)) (hc i)
  · have he : q * (1 - X) = C (p.eval 1) - p := by
      rw [← neg_sub, mul_neg, mul_comm, ← C_1, ← hq, neg_sub]
    have h := congrArg (aeval f) he
    rw [map_mul, map_sub, map_one, aeval_X, map_sub, hp, sub_zero,
      aeval_C, Algebra.algebraMap_eq_smul_one] at h
    exact LinearMap.congr_fun h x

open Function (Surjective)
variable {T C D : Type u} [CommRing T] [CommRing C] [CommRing D]
  [Algebra R T] [Algebra R C] [Algebra R D]

/-- A universal thickening of B. -/
structure Universal (p : T →ₐ[R] B) : Prop where
  surj : Surjective p
  sq : RingHom.ker p ^ 2 = ⊥
  fg : (RingHom.ker p).FG
  lift {C D : Type u} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    (q : C →ₐ[R] D) (hq : Surjective q) (hs : RingHom.ker q ^ 2 = ⊥) (g : B →ₐ[R] D) :
    ∃ h : T →ₐ[R] C, ∀ x, q (h x) = g (p x)

lemma ker_sq (p : T →ₐ[R] B) : (RingHom.ker p.kerSquareLift)^2 = ⊥ := by
  change (RingHom.ker p.kerSquareLift.toRingHom)^2 = ⊥
  rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]

lemma Universal.mkPoly [Algebra.FormallySmooth R T]
    (p : T →ₐ[R] B) (hp : Surjective p) (hfg : (RingHom.ker p).FG) :
    Universal p.kerSquareLift where
  surj := by
    intro b
    obtain ⟨x, rfl⟩ := hp b
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  sq := ker_sq p
  fg := by
    change (RingHom.ker p.kerSquareLift.toRingHom).FG
    rw [AlgHom.ker_kerSquareLift]
    exact Submodule.FG.map (Ideal.Quotient.mk ((RingHom.ker p.toRingHom)^2)).toSemilinearMap hfg
  lift {C D} _ _ _ _ q hq hs g := by
    let f := Algebra.FormallySmooth.liftOfSurjective (g.comp p) q hq ⟨2, hs⟩
    have hf (x) : q (f x) = g (p x) :=
      Algebra.FormallySmooth.liftOfSurjective_apply ..
    have h : (RingHom.ker p).map f ≤ RingHom.ker q := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      show q (f x) = 0
      rw [hf, RingHom.mem_ker.mp hx, map_zero]
    have he : ((RingHom.ker p)^2).map f ≤ ⊥ := by
      rw [Ideal.map_pow, ← hs]
      exact Ideal.pow_right_mono h _
    refine ⟨Ideal.Quotient.liftₐ _ f (fun x hx =>
      he (Ideal.mem_map_of_mem _ hx)), ?_⟩
    rintro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hf x

namespace Universal

variable {p : T →ₐ[R] B}

lemma deform {I : Ideal B} (hp : Universal p) (h : CentralTest R I) :
    ∃ τ : T →ₐ[R] T, (∀ x, p (τ x) = p x) ∧
      ∀ x : RingHom.ker p, ∃ y : RingHom.ker p,
        y ∈ (Ideal.comap p I) • (⊤ : Submodule T (RingHom.ker p)) ∧ τ x = y := by
  let K := RingHom.ker p
  let L := (Ideal.comap p I) • (⊤ : Submodule T K)
  let U : Ideal T := L.map K.subtype
  have hU : U ≤ K := fun _ ⟨x, _, e⟩ => e ▸ x.property
  let π : T ⧸ U →ₐ[R] B :=
    Ideal.Quotient.liftₐ _ p (fun _ h => RingHom.mem_ker.mp (hU h))
  obtain ⟨g, hg⟩ := h π (fun b =>
    let ⟨x, e⟩ := hp.surj b
    ⟨Ideal.Quotient.mk _ x, e⟩) (by
      intro x y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro (hx : x ∈ Ideal.comap p I) (hy : y ∈ K)
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨x • (⟨y, hy⟩ : K), Submodule.smul_mem_smul hx trivial, rfl⟩)
  have hk : RingHom.ker (Ideal.Quotient.mkₐ R U) ≤ K :=
    fun _ hx => hU (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨τ, e⟩ := hp.lift (Ideal.Quotient.mkₐ R U)
    Ideal.Quotient.mk_surjective
    (le_bot_iff.mp ((Ideal.pow_right_mono hk 2).trans_eq hp.sq)) g
  refine ⟨τ, fun x => (congrArg π (e x)).trans (hg _), fun x => ?_⟩
  have hτ : τ x ∈ U :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((e x).trans (by rw [RingHom.mem_ker.mp x.property, map_zero]))
  obtain ⟨y, hy, hv⟩ := hτ
  exact ⟨y, hy, hv.symm⟩

lemma annihilates (hp : Universal p) {x y} (hx : p x = 0) (hy : p y = 0) : x * y = 0 :=
  have h : x * y ∈ RingHom.ker p ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)
  (le_of_eq hp.sq) h

lemma correction {I : Ideal B} (hp : Universal p) (h : CentralTest R I) :
    ∃ (s : T) (δ : T → T), p s - 1 ∈ I ∧ (∀ x, p (δ x) = 0) ∧
      (∀ x y, δ (x + y) = δ x + δ y) ∧
      (∀ x y, δ (x * y) = x * δ y + y * δ x) ∧
      (∀ r, δ (algebraMap R T r) = 0) ∧
      (∀ x, p x = 0 → δ x = s * x) := by
  obtain ⟨τ, hτ, hτI⟩ := hp.deform h
  let K := RingHom.ker p
  have hτk (x : K) : p (τ x) = 0 := (hτ x).trans x.property
  let d (x : T) : K := ⟨x - τ x, RingHom.mem_ker.mpr (by rw [map_sub, hτ, sub_self])⟩
  let f : Module.End T K :=
    { toFun := fun x => ⟨τ x, hτk x⟩
      map_add' := fun x y => Subtype.ext (map_add τ _ _)
      map_smul' := fun a x => Subtype.ext ((map_mul τ _ _).trans (by
        have e : (a - τ a) * τ x = 0 := hp.annihilates (d a).property (hτk x)
        rw [sub_mul, sub_eq_zero] at e
        exact e.symm)) }
  have : Module.Finite T K := Module.Finite.of_fg hp.fg
  obtain ⟨s, v, hs, hv⟩ := inverse_mult f (Ideal.comap p I) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, e⟩ := hτI x
    exact (show f x = y from Subtype.ext e).symm ▸ hy)
  refine ⟨s, fun x => v (d x), by rw [← map_one p, ← map_sub]; exact hs,
    fun _ => (v _).property, fun x y => ?_, fun x y => ?_, fun r => ?_, fun x hx => ?_⟩
  all_goals dsimp only
  · have e : d (x+y) = d x + d y := Subtype.ext (by
      change x+y-τ (x+y) = (x-τ x)+(y-τ y)
      rw [map_add]; ring)
    rw [e, map_add]; rfl
  · have e : d (x*y) = x • d y + y • d x := Subtype.ext (by
      change x*y-τ (x*y) = x*(y-τ y) + y*(x-τ x)
      have z : (x-τ x) * (y-τ y) = 0 := hp.annihilates (d x).property (d y).property
      rw [map_mul]
      apply sub_eq_zero.mp
      calc
        _ = -((x-τ x) * (y-τ y)) := by ring
        _ = 0 := by rw [z, neg_zero])
    rw [e, map_add, map_smul, map_smul]; rfl
  · have e : d (algebraMap R T r) = 0 :=
      Subtype.ext (sub_eq_zero.mpr (τ.commutes r).symm)
    rw [e, map_zero]; rfl
  · exact congrArg Subtype.val (hv (⟨x, hx⟩ : K))

lemma smooth {I : Ideal B} (hp : Universal p) (h : CentralTest R I) :
    ∃ b : B, b - 1 ∈ I ∧ ∀ c, b ∣ c → Algebra.FormallySmooth R (Localization.Away c) := by
  obtain ⟨s, δ, hs, hd, ha, hm, hc, hk⟩ := hp.correction h
  refine ⟨p s, hs, fun c hsc => Algebra.FormallySmooth.iff_comp_surjective.mpr ?_⟩
  intro C _ _ J hj f
  let g := f.comp (IsScalarTower.toAlgHom R B (Localization.Away c))
  let q := Ideal.Quotient.mkₐ R J
  have unit (x : C) : IsUnit (q x) → IsUnit x :=
    (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hj⟩).mp
  obtain ⟨l, hl⟩ := hp.lift q Ideal.Quotient.mk_surjective
    (by change (RingHom.ker (Ideal.Quotient.mk J))^2 = ⊥; rw [Ideal.mk_ker, hj]) g
  have hls : IsUnit (l s) := unit _ <| by
    rw [hl]
    apply IsUnit.map f
    rw [isUnit_iff_dvd_one]
    exact (map_dvd _ hsc).trans (IsLocalization.Away.algebraMap_isUnit c).dvd
  obtain ⟨a, hea⟩ := isUnit_iff_exists_inv'.mp hls
  let z x := l x - a * l (δ x)
  have zz (r : R) : z (algebraMap R T r) = algebraMap R C r := by simp [z, hc]
  let l' : T →ₐ[R] C :=
    { toFun := z
      commutes' := zz
      map_one' := by simpa using zz 1
      map_zero' := by simpa using zz 0
      map_add' := fun x y => by simp only [z, ha, map_add]; ring
      map_mul' := fun x y => by
        have e : l (δ x) * l (δ y) = 0 := by
          rw [← map_mul, hp.annihilates (hd x) (hd y), map_zero]
        apply sub_eq_zero.mp
        calc
          _ = -a^2 * (l (δ x) * l (δ y)) := by simp only [z, hm, map_add, map_mul]; ring
          _ = 0 := by rw [e, mul_zero] }
  let t := p.liftOfSurjective hp.surj l' (by
    intro x hx
    show l x - a * l (δ x) = 0
    rw [hk x hx, map_mul, ← mul_assoc, hea, one_mul, sub_self])
  have ht (b) : q (t b) = g b := by
    obtain ⟨x, rfl⟩ := hp.surj b
    unfold t
    rw [AlgHom.liftOfSurjective_apply]
    change q (l x - a * l (δ x)) = _
    rw [map_sub, map_mul, hl, hl, hd, map_zero, mul_zero, sub_zero]
  have hu (y : Submonoid.powers c) : IsUnit (t y) := unit _ <| by
    rw [ht]
    exact IsUnit.map f (IsLocalization.map_units _ y)
  refine ⟨IsLocalization.liftAlgHom hu, IsLocalization.algHom_ext (Submonoid.powers c)
    (AlgHom.ext fun b => ?_)⟩
  change q ((IsLocalization.liftAlgHom hu) (algebraMap B (Localization.Away c) b)) = g b
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact ht b

end Universal

/-- Under a finite presentation hypothesis,
this central lifting test gives actual smoothness
after shrinking by a principal open. -/
public lemma CentralTest.smooth [Algebra.FinitePresentation R B]
    {I : Ideal B} (h : CentralTest R I) :
    ∃ b : B, b - 1 ∈ I ∧ ∀ c, b ∣ c → Algebra.Smooth R (Localization.Away c) := by
  obtain ⟨_, p, hp, hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := B)
  obtain ⟨b, hb, hs⟩ := (Universal.mkPoly p hp hfg).smooth h
  refine ⟨b, hb, fun c hc => ?_⟩
  have := hs c hc
  have := Algebra.FinitePresentation.trans R B (Localization.Away c)
  exact ⟨inferInstance, inferInstance⟩

/-! ### A criterion for lifting smooth algebras -/

open scoped TensorProduct
open Algebra.TensorProduct (includeRight includeRight_surjective)

@[expose] public def Lifts (R k A : Type u) [CommRing R] [CommRing k]
    [Algebra R k] [CommRing A] [Algebra k A] : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
    Algebra.Smooth R B ∧ Nonempty (k ⊗[R] B ≃ₐ[k] A)

variable (k : Type u) [CommRing k] [Algebra R k]
variable {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower R k A]

/-- The map of B onto A is infinitesimally rigid over k. -/
@[expose] public def FiberTest (f : B →ₐ[R] A) : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower R k T]
    (q : T →ₐ[k] A), (RingHom.ker q)^2 = ⊥ →
    ∀ g : B →ₐ[R] T, (∀ b, q (g b) = f b) → ∀ b, f b = 0 → g b = 0

lemma extend (f : B →ₐ[R] A) :
    ∃ g : k ⊗[R] B →ₐ[k] A, ∀ b, g (includeRight b) = f b := by
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId k A) f (fun _ _ => .all ..), fun b => ?_⟩
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

omit [IsScalarTower R k A] in
lemma pickAux [Algebra.FinitePresentation k A]
    (f : B →ₐ[R] A) (hf : Surjective f) (h : FiberTest k f)
    [Algebra k C] [IsScalarTower R k C] [Algebra.FinitePresentation k C]
    (r : B →ₐ[R] C) (hr : Surjective r) (g : C →ₐ[k] A) (hg : ∀ b, g (r b) = f b) :
    ∃ t, f t = 1 ∧ ∀ b, f b = 0 → r (t*b) = 0 := by
  have surj : Surjective g := by
    intro a
    obtain ⟨b, rfl⟩ := hf a
    exact ⟨_, hg b⟩
  let I := RingHom.ker g.toRingHom
  have le : I ≤ I • I := by
    rw [Ideal.smul_eq_mul, ← sq]
    intro x hx
    obtain ⟨b, rfl⟩ := hr x
    refine Ideal.Quotient.eq_zero_iff_mem.mp (h g.kerSquareLift ?_
      ((Ideal.Quotient.mkₐ R (I^2)).comp r) hg b
      ((hg b).symm.trans hx))
    exact ker_sq g
  obtain ⟨t, ht, he⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I I
    (Algebra.FinitePresentation.ker_fG_of_surjective g surj) le
  obtain ⟨x, rfl⟩ := hr t
  change g (r x - 1) = 0 at ht
  rw [map_sub, hg, map_one, sub_eq_zero] at ht
  exact ⟨x, ht, fun b hb => (map_mul _ _ _).trans (he _ ((hg b).trans hb))⟩

lemma localFiber (hk : Surjective (algebraMap R k)) (f : B →ₐ[R] A) (hf : Surjective f)
    (t d : B) (hd : f d = 1) (htd : t ∣ d)
    (ht : ∀ b, f b = 0 → (includeRight (t*b) : k ⊗[R] B) = 0)
    (L : Type u) [CommRing L] [Algebra R L] [Algebra B L] [IsScalarTower R B L]
    [IsLocalization.Away d L] :
    Nonempty (k ⊗[R] L ≃ₐ[k] A) := by
  have hd' (x : Submonoid.powers d) : IsUnit (f x) := by
    obtain ⟨n, hn⟩ := x.property
    rw [← hn, map_pow, hd, one_pow]
    exact isUnit_one
  let g : L →ₐ[R] A := IsLocalization.liftAlgHom hd'
  obtain ⟨w, hw⟩ := extend k g
  let j : B →ₐ[R] k ⊗[R] L := includeRight.comp (IsScalarTower.toAlgHom R B L)
  have hj (b) : w (j b) = f b :=
    (hw (algebraMap B L b)).trans (IsLocalization.lift_eq _ _)
  obtain ⟨m, hm⟩ := extend k j
  have unit : IsUnit (j d) :=
    (IsLocalization.Away.algebraMap_isUnit (S := L) d).map includeRight
  have ut : IsUnit (j t) :=
    isUnit_iff_dvd_one.mpr ((map_dvd j htd).trans unit.dvd)
  refine ⟨AlgEquiv.ofBijective w ⟨(injective_iff_map_eq_zero w).mpr ?_, fun a => ?_⟩⟩
  · intro x hx
    obtain ⟨l, rfl⟩ := includeRight_surjective L hk x
    obtain ⟨n, b, h⟩ := IsLocalization.Away.surj d l
    have e : includeRight l * (j d)^n = j b := by
      change includeRight l * (includeRight (algebraMap B L d))^n = _
      rw [← map_pow, ← map_mul, h]; rfl
    have fb : f b = 0 := by rw [← hj, ← e, map_mul, hx, zero_mul]
    apply (unit.pow n).mul_right_cancel
    rw [zero_mul, e]
    apply ut.mul_left_cancel
    rw [mul_zero, ← map_mul, ← hm, ht b fb, map_zero]
  · obtain ⟨b, rfl⟩ := hf a
    exact ⟨_, hj b⟩

/-- Criterion: if we have an fp R-algebra B mapping onto the k-algebra A,
passing both the central and fiber tests, then A
lifts to a smooth algebra over R. -/
public theorem lifts_of_tests [Algebra.FinitePresentation R B]
    [Algebra.FinitePresentation k A] (hk : Surjective (algebraMap R k))
    (f : B →ₐ[R] A) (hf : Surjective f)
    (central : CentralTest R (RingHom.ker f))
    (fiber : FiberTest k f) :
    Lifts R k A := by
  obtain ⟨s, hs, hsm⟩ := central.smooth
  have es : f s = 1 := by
    have h : f (s - 1) = 0 := hs
    rwa [map_sub, map_one, sub_eq_zero] at h
  obtain ⟨g, hg⟩ := extend k f
  obtain ⟨t, ht, h⟩ := pickAux k f hf fiber includeRight (includeRight_surjective B hk) g hg
  exact ⟨Localization.Away (s*t), inferInstance, inferInstance, hsm _ (dvd_mul_right ..),
    localFiber k hk f hf t _ (by rw [map_mul, es, ht, mul_one]) (dvd_mul_left ..) h _⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift
