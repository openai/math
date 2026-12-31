module

public import OAI.NumberTheory.Langlands.WD.Defs
public import OAI.NumberTheory.Langlands.GM.Component
public import OAI.NumberTheory.Langlands.GM.Common
import OAI.NumberTheory.Langlands.GM.RationalPoints
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.FiniteStability
import OAI.NumberTheory.Langlands.GMMatrix

/-!
# Scaling monodromy within a connected orbit
-/

public section
noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.GM
open LAG Set
variable {k : Type} [Field k] [IsAlgClosed k]

section
open scoped TensorProduct Polynomial

/-- Finite-type domains sharing a polynomial subalgebra have
a compatible pair of specializations. -/
private theorem fiber {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    {i : k[X] →ₐ[k] A} {j : k[X] →ₐ[k] B}
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (a : A →ₐ[k] k) (b : B →ₐ[k] k), ∀ p, a (i p) = b (j p) := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] B
  have : Algebra.FiniteType k (A ⊗[k[X]] B) :=
    .trans (S := A) inferInstance inferInstance
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k[X] A B hi hj
  obtain ⟨e⟩ := exists_specialization (A := A ⊗[k[X]] B) (k := k)
  let l : A →ₐ[k[X]] A ⊗[k[X]] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[k[X]] A ⊗[k[X]] B := Algebra.TensorProduct.includeRight
  exact ⟨e.comp (l.restrictScalars k), e.comp (r.restrictScalars k), fun p =>
    congrArg e ((l.commutes p).trans (r.commutes p).symm)⟩

variable {V : Type} [Coord k V]

omit [IsAlgClosed k] in
private theorem inj_of_infinite (f : coord k V) (hf : (range f.val).Infinite) :
    Function.Injective (Polynomial.aeval f : k[X] →ₐ[k] coord k V) := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  refine hf.mono ?_
  rintro _ ⟨x, rfl⟩
  change Polynomial.aeval (point k x f) p = Polynomial.aeval (point k x f) q
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, h]

private theorem collision [Affine k V] (h : ZIrred k (univ : Set V))
    {f g : V → k} (hf : Regular k f) (hg : Regular k g)
    (fi : (range f).Infinite) (gi : (range g).Infinite) :
    ∃ x y, f x = g y := by
  have := h.prime
  rw [vanIdeal_univ] at this
  have := IsDomain.of_bot_isPrime (coord k V)
  have := finiteType_coord k V
  let f' : coord k V := ⟨f, hf.mem⟩
  let g' : coord k V := ⟨g, hg.mem⟩
  obtain ⟨a, b, e⟩ := fiber (inj_of_infinite f' fi) (inj_of_infinite g' gi)
  obtain ⟨x, rfl⟩ := Affine.point_surjective a
  obtain ⟨y, rfl⟩ := Affine.point_surjective b
  refine ⟨x, y, ?_⟩
  change point k x f' = point k y g'
  simpa only [Polynomial.aeval_X] using e Polynomial.X

variable {G : Type} [Group G] [Coord k G] [RegularGroup k G] [Affine k G]

/-- If a closed subgroup with a multiplicative-coordinate
projection contains a point of infinite-order projection, then that
projection is surjective on the identity component. -/
private theorem exists_scale {D : Subgroup (G × kˣ)} (hc : ZClosed k (D : Set (G × kˣ)))
    {w : G × kˣ} (hw : w ∈ D) (hi : ¬ IsOfFinOrder w.2)
    (t : kˣ) : ∃ g, (g, t) ∈ idComp k D := by
  let H := idComp k D
  have : Affine k H := (zClosed_idComp hc).affine
  have irr : ZIrred k (univ : Set H) :=
    zIrred_subtype_iff.mpr (by simpa using (zIrred_idComp (G := D)))
  let f (x : H) : k := x.val.2.val
  have hf : Regular k f := regular_subtype_val.snd.units_val
  have hfi : (range f).Infinite := by
    obtain ⟨n, hn, -, hw'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
      (H := H) Subgroup.IsFiniteRelIndex.relIndex_ne_zero hw
    have h : Function.Injective fun m : ℕ ↦ ((w.2 ^ n) ^ m).val :=
      Units.val_injective.comp (injective_pow_iff_not_isOfFinOrder.mpr fun h =>
        hi (h.of_pow hn.ne'))
    refine (infinite_range_of_injective h).mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨_, H.pow_mem hw'.1 m⟩, rfl⟩
  let g (x : H) := t.val * f x
  have hg : Regular k g := regular_const.mul hf
  have hgi : (range g).Infinite := by
    rw [show g = (t.val * ·) ∘ f from rfl, range_comp]
    exact hfi.image (fun _ _ _ _ => mul_left_cancel₀ t.ne_zero)
  obtain ⟨x, y, e⟩ := collision irr hf hg hfi hgi
  have hh : x.val.2 / y.val.2 = t := by
    rw [show x.val.2 = t * y.val.2 from Units.ext e, mul_div_cancel_right]
  exact ⟨x.val.1 / y.val.1, hh ▸ H.div_mem x.2 y.2⟩

end

open WeilDegree

variable [CharZero k] {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    {n : Type} [Fintype n] [DecidableEq n] {J : Subgroup (Gl n k)}

/-- Let W act in a closed matrix subgroup J via a WD pair.
All scalings of monodromy are achieved by conjugations in the
identity component of J centralizing W. Use the identity component
of the closure of W with its scale character: every scale occurs
(`exists_scale`); commutators with W have only finitely many values,
so are trivial. -/
theorem scaleWD (hj : ZClosed k (J : Set (Gl n k)))
    (D : WD k W) (b : Module.Basis n k D)
    (r : W →* J) (hr : ∀ w, D.r.toMatrix b w = (r w).val.val)
    (u : k) (hu : u ≠ 0) :
    let N := LinearMap.toMatrix b b D.N
    ∃ a ∈ idComp k J, (∀ w, Commute a (r w).val) ∧
      a.val * N * (a⁻¹).val = u • N := by
  intro N
  let r' := J.subtype.comp r
  let f := r'.prod (normChar W k).toHomUnits
  let H := zClosureGroup k f.range
  have hinf : ¬ IsOfFinOrder (f (frob W)).2 := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨m, hm, e⟩
    have h : (normChar W k (frob W)) ^ m = 1 := congrArg Units.val e
    rw [normChar_apply, deg_frob, zpow_one, ← Nat.cast_pow,
      Nat.cast_eq_one] at h
    exact (one_lt_pow₀ one_lt_q hm.ne').ne' h
  let u' := Units.mk0 u hu
  obtain ⟨a, ha⟩ := exists_scale (D := H) zClosed_zClosureGroup
    (le_zClosureGroup ⟨_, rfl⟩) hinf u'
  refine ⟨a, ?proj, ?comm, ?scale⟩
  case proj =>
    have hl : (H : Set (Gl n k × kˣ)) ⊆ Prod.fst ⁻¹' (J : Set (Gl n k)) := by
      refine zClosure_minimal ?_ (hj.preimage regular_fst)
      rintro _ ⟨w, rfl⟩
      exact (r w).2
    have hl' : Prod.fst '' (idComp k H : Set (Gl n k × kˣ)) ⊆ (J : Set (Gl n k)) :=
      image_subset_iff.mpr (fun _ hx => hl (idComp_le hx))
    exact subset_idComp hl' (zIrred_idComp.image regular_fst)
      ⟨1, one_mem _, rfl⟩ ⟨_, ha, rfl⟩
  case scale =>
    let s := {x : Gl n k × kˣ | x.1.val * N = x.2.val • (N * x.1.val)}
    have hs : ZClosed k s :=
      zClosed_eq (regular_fst.units_val.mul regular_const)
        (regular_snd.units_val.smul (regular_const.mul regular_fst.units_val))
    have hl : (H : Set _) ⊆ s := by
      refine zClosure_minimal ?_ hs
      rintro _ ⟨w, rfl⟩
      change (r w).val.val * N = (normChar W k w) • (N * (r w).val.val)
      rw [← hr, FRep.toMatrix_apply]
      unfold N
      rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_smul]
      exact congrArg _ (LinearMap.ext (D.relation w))
    have he : a.val * N = u • (N * a.val) := hl (idComp_le ha)
    rw [he, smul_mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  case comm =>
    intro w
    let I := {v : W | deg v = 0}
    let t := D.r.toMatrix b '' I
    have ht : t.Finite := by
      rw [show t = (LinearMap.toMatrix b b) '' (D.r.ρ '' I)
        by rw [image_image]; rfl]
      exact (D.openKer.finite_image compact_ker).image _
    let p (x : Gl n k × kˣ) := x.1 * r' w / (r' w * x.1)
    let s (z : M n k) := {x | (p x).val = z}
    have hs (z) (_ : z ∈ t) : ZClosed k (s z) := by
      have hp : Regular k p := by
        unfold p
        simp only [div_eq_mul_inv]
        fun_prop
      exact zClosed_eq hp.units_val regular_const
    have hl : (H : Set _) ⊆ ⋃ z ∈ t, s z := by
      refine zClosure_minimal ?_ (zClosed_biUnion ht hs)
      rintro _ ⟨v, rfl⟩
      refine mem_biUnion (x := (p (f v)).val)
        ⟨v * w / (w * v), ?_, ?_⟩ rfl
      · change deg _ = 0
        simp [add_comm]
      · rw [hr]
        change (r' (v * w / (w * v))).val = _
        rw [map_div, map_mul, map_mul]
        rfl
    obtain ⟨z, -, he⟩ := zIrred_idComp.subset_of_biUnion ht hs
      (fun _ hx => hl (idComp_le hx))
    have he' : p (a, u') = p 1 := Units.ext ((he ha).trans (he (one_mem _)).symm)
    change a * r' w = r' w * a
    simpa [p, div_eq_one] using he'
end OAI.NumberTheory.Langlands.GM
