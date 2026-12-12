module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball.Evaluation
public import OAI.NumberTheory.Transcendence.TateAlgebra.FiniteTests
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Dimension of quotients under dense algebra maps

Maximal ideals in a strict Tate algebra are recovered from their pullbacks
under an algebra map with dense image. For noetherian sources this bounds
the dimension of a quotient by the dimension of the corresponding quotient
in the source.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball

open TateAlgebra

variable {ι : Type} [Finite ι] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]

lemma finite_max {A : Type*} [CommRing A] [Algebra K A]
    (g : Ball ι K →ₐ[K] A) (hg : Function.Surjective g)
    (m : Ideal A) (hm : m.IsMaximal) : FiniteDimensional K (A ⧸ m) :=
  T.finite_field' (by let := Ideal.Quotient.field m; exact Field.toIsField _)
    ((Ideal.Quotient.mkₐ K m).comp g) ((Ideal.Quotient.mkₐ_surjective K m).comp hg)

lemma detect (I : Ideal (Ball ι K)) (x : Ball ι K)
    (h : ∀ L : Ball ι K →ₗ[K] K, Continuous L → (∀ y ∈ I, L y = 0) → L x = 0) : x ∈ I := by
  let q := Ideal.Quotient.mkₐ K I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine finite_test (finite_max q (Ideal.Quotient.mkₐ_surjective K I)) (fun a l => ?_)
  rw [map_zero, map_zero]
  refine h (l.comp (a.comp q).toLinearMap) (T.testsContinuous _ (a.comp q) l) (fun y hy => ?_)
  change l (a (q y)) = 0
  rw [show q y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero, map_zero]

lemma isClosed_ideal (I : Ideal (Ball ι K)) : IsClosed (I : Set (Ball ι K)) :=
  isClosed_of_closure_subset fun x hx =>
    detect I x (fun _ h e => closure_minimal (fun _ => e _) (isClosed_eq h continuous_const) hx)

variable {A : Type*} [CommRing A] [Algebra K A]

lemma map_comap (f : A →ₐ[K] Ball ι K) (hf : DenseRange f)
    (m : Ideal (Ball ι K)) (hm : m.IsMaximal) :
    (m.comap f).map f = m := by
  refine le_antisymm Ideal.map_comap_le (fun x hx => detect _ _ (fun L c h => ?_))
  have := finite_max (AlgHom.id K _) Function.surjective_id m hm
  let q := Ideal.Quotient.mkₐ K m
  let u := (q.comp f).toLinearMap
  have hub : LinearMap.ker u ≤ LinearMap.ker (L.comp f.toLinearMap) := by
    intro y hy
    exact h (f y) (Ideal.mem_map_of_mem f (I := m.comap f)
      (show f y ∈ m from Ideal.Quotient.eq_zero_iff_mem.mp hy))
  let v := (LinearMap.ker u).liftQ _ hub
  obtain ⟨l,e⟩ := (v.comp u.quotKerEquivRange.symm.toLinearMap).exists_extend
  have r (y : Ball ι K) : l (q y) = L y := by
    refine hf.induction_on y (isClosed_eq (T.testsContinuous _ q l) c) (fun a => ?_)
    have ha : u a ∈ u.range := ⟨a, rfl⟩
    refine (DFunLike.congr_fun e ⟨u a, ha⟩).trans ?_
    change v (u.quotKerEquivRange.symm ⟨u a, ha⟩) = _
    exact congrArg v (u.quotKerEquivRange_symm_apply_image a ha)
  rw [← r, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

section

variable {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]

/-- Testing reflection of maximal ideals suffices. -/
lemma dim_le_of_map_comap (g : R →+* S)
    (hg : ∀ m : Ideal S, m.IsMaximal → (m.comap g).map g = m) :
    ringKrullDim S ≤ ringKrullDim R := by
  let := g.toAlgebra
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro m hm
  have h := Ideal.height_le_height_add_of_liesOver (m.under R) m
  have e : (m.under R).map (algebraMap R S) = m := hg m hm
  rw [e] at h
  simp at h
  exact (WithBot.coe_le_coe.mpr h).trans Ideal.height_le_ringKrullDim_of_isPrime

lemma dim_quotient_le_of_map_comap (g : R →+* S)
    (hg : ∀ m : Ideal S, m.IsMaximal → (m.comap g).map g = m)
    (I : Ideal R) (J : Ideal S) (h : I ≤ J.comap g) :
    ringKrullDim (S ⧸ J) ≤ ringKrullDim (R ⧸ I) := by
  let t := Ideal.quotientMap J g h
  have e : (Ideal.Quotient.mk J).comp g = t.comp (Ideal.Quotient.mk I) :=
    RingHom.ext fun x => (Ideal.quotientMap_mk (H := h) (x := x)).symm
  refine dim_le_of_map_comap t (fun m hm => ?_)
  have E := congrArg (Ideal.map (Ideal.Quotient.mk J)) (hg (m.comap (Ideal.Quotient.mk J))
    (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective))
  rw [Ideal.map_map, Ideal.comap_comap, e, ← Ideal.map_map, ← Ideal.comap_comap,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at E
  exact E

end

omit [Finite ι] in
lemma dense_of_X (f : A →ₐ[K] Ball ι K) (h : ∀ i, ∃ a, f a = T.X i) : DenseRange f := by
  choose a ha using h
  intro x
  change x ∈ f.range.topologicalClosure
  induction x using T.induction with
  | closed => exact f.range.isClosed_topologicalClosure
  | add _ _ h h' => exact add_mem h h'
  | monomial c d =>
    apply f.range.le_topologicalClosure
    exact ⟨c • mon a d, by simp [map_mon, ha]⟩

omit [Finite ι] in
/-- An affine-change-of-variables criterion for density. -/
lemma dense_diag (f : A →ₐ[K] Ball ι K)
    (a : ι → A) (c s : ι → K) (hs : ∀ i, s i ≠ 0)
    (h : ∀ i, f (a i) = algebraMap K _ (c i) + algebraMap K _ (s i) * T.X i) :
    DenseRange f := by
  refine dense_of_X f (fun i => ⟨(s i)⁻¹ • (a i - algebraMap K _ (c i)), ?_⟩)
  rw [map_smul, map_sub, AlgHom.commutes, h, add_sub_cancel_left, ← Algebra.smul_def,
    inv_smul_smul₀ (hs i)]

omit [Finite ι] in
lemma dense_restrict (c s : Point ι K) (hs : ∀ i, s.val i ≠ 0) :
    DenseRange (restrict c s) :=
  dense_diag _ T.X c.val s.val hs (restrict_X c s)

lemma dim_restrict_le (c s : Point ι K) (hs : ∀ i, s.val i ≠ 0) (I : Ideal (Ball ι K)) :
    ringKrullDim (Ball ι K ⧸ I.map (restrict c s)) ≤ ringKrullDim (Ball ι K ⧸ I) :=
  dim_quotient_le_of_map_comap (restrict c s).toRingHom
    (map_comap _ (dense_restrict c s hs)) _ _ Ideal.le_comap_map

omit [Finite ι] in
lemma dense_poly :
    DenseRange (MvPolynomial.aeval T.X : MvPolynomial ι K →ₐ[K] Ball ι K) :=
  dense_of_X _ (fun i => ⟨MvPolynomial.X i, MvPolynomial.aeval_X ..⟩)

lemma dim_poly (k : Type*) [Field k] :
    ringKrullDim (MvPolynomial ι k) = Nat.card ι := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]

lemma dim_le : ringKrullDim (Ball ι K) ≤ Nat.card ι := by
  let f : MvPolynomial ι K →ₐ[K] Ball ι K := MvPolynomial.aeval T.X
  exact (dim_le_of_map_comap f.toRingHom (map_comap f dense_poly)).trans_eq (dim_poly K)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball
