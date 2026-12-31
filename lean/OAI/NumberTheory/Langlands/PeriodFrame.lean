module

public import OAI.NumberTheory.Langlands.RegularExact
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Module.Submodule.Union

/-!
# A period basis with coefficients

For a regular ring action, finite constant extension K/k, coefficient field E
infinite, admissibility in the sense of generation implies existence of a basis
of periods.

Put S = E ⊗ A and R = E ⊗ K. We first choose (dim X) generating candidates:
periods whose determinant avoids the extensions to S of the maximal ideals of R.
This is possible because there are only finitely many ideals in this list, E is
infinite, and periods generate.

We use coefficient projections (under a K-basis of A for example). A relation on
periods stays a relation when we apply a coefficient projection S → R to its scalars,
by regularity. Now any period times the determinant lies in the span of our candidates,
so the same holds for any period times any coefficient of the determinant. But these
coefficients generate the unit ideal in R. Thus the candidates do generate.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.PeriodAux

open Module
open scoped TensorProduct

section Basis

variable {E S M I : Type} [Field E] [Infinite E] [CommRing S]
  [AddCommGroup M] [Module S M] [Fintype I] [DecidableEq I]

private theorem det_relation (b : Basis I S M) (v : I → M) (x : M) :
    ∃ f : I → S, b.det v • x = ∑ i, f i • v i := by
  refine ⟨(b.toMatrix v).cramer (b.repr x), ?_⟩
  apply b.repr.injective
  rw [b.det_apply, map_smul, map_sum]
  ext i
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
  refine (congrFun (Matrix.mulVec_cramer (b.toMatrix v) (b.repr x)).symm i).trans ?_
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, Basis.toMatrix_apply]

variable [Algebra E S] [Module E M] [IsScalarTower E S M]

private theorem avoid_det {J : Type} [Finite J] (m : J → Ideal S) (hm : ∀ j, m j ≠ ⊤)
    (b : Basis I S M) (D : Submodule E M) (hD : Submodule.span S (D : Set M) = ⊤) :
    ∃ v : I → M, (∀ i, v i ∈ D) ∧ (∀ j, b.det v ∉ m j) := by
  suffices ∀ t : Finset I, ∃ v : I → M, (∀ i ∈ t, v i ∈ D) ∧ ∀ j, b.det v ∉ m j by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨b, by simp, fun j => by rw [b.det_self, ← Ideal.ne_top_iff_one]; exact hm j⟩
  | @insert i t hit ih =>
    obtain ⟨v, hv, hd⟩ := ih
    let L : M →ₗ[S] S := b.det.toMultilinearMap.toLinearMap v i
    let U (j) := Submodule.comap L (m j)
    let Q (j) := Submodule.comap D.subtype ((U j).restrictScalars E)
    have hQ (j) : Q j ≠ ⊤ := by
      intro h
      have hU : ⊤ ≤ U j := by
        rw [← hD, Submodule.span_le]
        exact fun x hx => show (⟨x, hx⟩ : D) ∈ Q j from h.ge Submodule.mem_top
      have : L (v i) ∈ m j := hU Submodule.mem_top
      change b.det (Function.update v i (v i)) ∈ m j at this
      rw [Function.update_eq_self] at this
      exact hd j this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Q hQ
    refine ⟨Function.update v i x, ?_, hx⟩
    intro k hk
    by_cases h : k = i
    · subst k; rw [Function.update_self]; exact x.prop
    · rw [Function.update_of_ne h]
      exact hv k ((Finset.mem_insert.mp hk).resolve_left h)

private theorem coefficient_basis [Nontrivial S] {R Λ : Type} [CommRing R]
    [Finite (MaximalSpectrum R)] (π : R →+* S)
    (c : Λ → S → R)
    (hproper : ∀ m : Ideal R, m ≠ ⊤ → m.map π ≠ ⊤)
    (hdetect : ∀ (m : Ideal R) (s : S), (∀ l, c l s ∈ m) → s ∈ m.map π)
    (b : Basis I S M) (D : Submodule E M) (hD : Submodule.span S (D : Set M) = ⊤)
    (hop : ∀ l, ∃ P : M →+ M, ∀ (s : S) x, x ∈ D → P (s • x) = π (c l s) • x) :
    ∃ b' : Basis I S M, ∀ i, b' i ∈ D := by
  obtain ⟨v, hv, hd⟩ := avoid_det
    (fun m : MaximalSpectrum R => m.asIdeal.map π) (fun m => hproper _ m.isMaximal.ne_top)
    b D hD
  let N := Submodule.span S (Set.range v)
  have hN : ⊤ ≤ N := by
    rw [← hD, Submodule.span_le]
    intro x hx
    let J : Ideal R := (N.colon {x}).comap π
    have hJ : J = ⊤ := by
      by_contra h
      obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal J h
      apply hd ⟨m, hm⟩
      apply hdetect
      intro l
      apply hm'
      apply Submodule.mem_colon_singleton.mpr
      obtain ⟨P, hP⟩ := hop l
      obtain ⟨f, hf⟩ := det_relation b v x
      rw [← hP _ x hx, hf, map_sum]
      refine N.sum_mem fun i _ => ?_
      rw [hP _ _ (hv i)]
      exact N.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    have : π 1 • x ∈ N :=
      Submodule.mem_colon_singleton.mp (show 1 ∈ J from hJ.ge Submodule.mem_top)
    rw [map_one, one_smul] at this
    exact this
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hN
    (finrank_eq_card_basis b).symm
  exact ⟨Basis.mk hli hN, by simpa using hv⟩

end Basis

private theorem map_proper_of_proj {R S : Type} [CommRing R] [CommRing S]
    (π : R →+* S) (C : S →+ R) (hC : C 1 = 1)
    (hmul : ∀ r t, C (π r * t) = r * C t)
    (m : Ideal R) (hm : m ≠ ⊤) : m.map π ≠ ⊤ := by
  have H (x : S) (hx : x ∈ m.map π) :
      ∀ t, C (x * t) ∈ m := by
    rw [Ideal.map, Ideal.span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      intro t
      rw [hmul]
      exact m.mul_mem_right _ hr
    | zero => intro; rw [zero_mul, map_zero]; exact m.zero_mem
    | add _ _ _ _ ih ih' => intro; rw [add_mul, map_add]; exact m.add_mem (ih _) (ih' _)
    | smul r x _ ih => intro; rw [smul_eq_mul, mul_comm r x, mul_assoc]; exact ih _
  intro he
  have hz := H 1 (he.ge Submodule.mem_top) 1
  rw [one_mul, hC] at hz
  exact ((Ideal.ne_top_iff_one _).mp hm) hz


end OAI.NumberTheory.Langlands.PeriodAux

namespace OAI.NumberTheory.Langlands

open Module Filter
open scoped TensorProduct

variable {k E A K : Type} [Field k] [Field E] [Algebra k E]
  [CommRing A] [Algebra k A] [Field K] [Algebra k K]
  {V : Type} [AddCommGroup V] [Module E V]

local notation "j(" ι ")" => Algebra.TensorProduct.map (AlgHom.id E E) ι

/-- Abstract good comparison: span, constants, and coefficient projections.
A convenient common denominator for ordinary periods and graded comparison. -/
public structure PT.Comparison (ι : K →ₐ[k] A)
    (D : Submodule E (PT k E V A)) : Prop where
  nontrivial : Nontrivial A
  span : Submodule.span (E ⊗[k] A) (D : Set (PT k E V A)) = ⊤
  const : ∀ c x, x ∈ D → PT.rmul k E V (ι c) x ∈ D
  op : ∀ L : A →ₗ[k] K, (∀ c a, L (ι c * a) = c * L a) →
    ∃ P : PT k E V A →+ PT k E V A, ∀ a x, x ∈ D →
      P (PT.rmul k E V a x) = PT.rmul k E V (ι (L a)) x

namespace PT.Comparison
variable {ι : K →ₐ[k] A} {D : Submodule E (PT k E V A)} (h : PT.Comparison ι D)

include h in
public theorem smul (r : E ⊗[k] K) {x : PT k E V A} (hx : x ∈ D) :
    j(ι) r • x ∈ D := by
  induction r using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [map_add, add_smul]; exact D.add_mem ih ih'
  | tmul =>
    rw [Algebra.TensorProduct.map_tmul, PT.tmul_smul]
    exact D.smul_mem _ (h.const _ x hx)

include h in
public theorem op_tensor (L : A →ₗ[k] K) (hL : ∀ c a, L (ι c * a) = c * L a) :
    ∃ P : PT k E V A →+ PT k E V A, ∀ (s : E ⊗[k] A) x, x ∈ D →
      P (s • x) = j(ι) (L.baseChange E s) • x := by
  obtain ⟨P, hP⟩ := h.op L hL
  refine ⟨P, fun s x hx => ?_⟩
  induction s using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [add_smul, map_add, ih, ih', map_add, map_add, add_smul]
  | tmul =>
    rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      PT.tmul_smul, PT.tmul_smul, ← map_smul, hP _ _ (D.smul_mem _ hx), map_smul]

section

variable [Algebra K A] [IsScalarTower k K A]
local notation "iKA" => IsScalarTower.toAlgHom k K A

private theorem coefficient_mul (L : A →ₗ[K] K) (r : E ⊗[k] K) (s : E ⊗[k] A) :
    (L.restrictScalars k).baseChange E (j(iKA) r * s) =
      r * (L.restrictScalars k).baseChange E s := by
  induction r using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [map_add, add_mul, map_add, ih, ih', add_mul]
  | tmul =>
    induction s using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [mul_add, map_add, ih, ih', map_add, mul_add]
    | tmul =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.restrictScalars_apply, IsScalarTower.toAlgHom_apply, ← Algebra.smul_def,
        map_smul, smul_eq_mul, LinearMap.restrictScalars_apply]

private theorem map_proper [Nontrivial A] (m : Ideal (E ⊗[k] K)) (hm : m ≠ ⊤) :
    m.map (j(iKA)).toRingHom ≠ ⊤ := by
  obtain ⟨L, hL⟩ := PeriodAux.exists_linear_one K A
  let C := (L.restrictScalars k).baseChange E
  have hC : C 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul,
      LinearMap.restrictScalars_apply, hL]
    rfl
  exact PeriodAux.map_proper_of_proj _ C.toAddMonoidHom hC
    (coefficient_mul (k := k) (E := E) L) m hm

private theorem expansion {I : Type} (b : Basis I K A) (x : E ⊗[k] A) :
    ∀ᶠ s : Finset I in atTop,
      ∑ i ∈ s, j(iKA) (((b.coord i).restrictScalars k).baseChange E x) *
        ((1 : E) ⊗ₜ[k] b i) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add _ _ ih ih' =>
    filter_upwards [ih, ih'] with s hx hy
    simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | tmul e a =>
    filter_upwards [PeriodAux.eventually_sum_coord b a] with s hs
    simp only [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, IsScalarTower.toAlgHom_apply, ← Algebra.smul_def,
      ← TensorProduct.tmul_sum, hs]

private theorem detect (m : Ideal (E ⊗[k] K)) (x : E ⊗[k] A)
    (hx : ∀ L : A →ₗ[K] K, (L.restrictScalars k).baseChange E x ∈ m) :
    x ∈ m.map (j(iKA)).toRingHom := by
  classical
  obtain ⟨s, hs⟩ := (expansion (Module.Free.chooseBasis K A) x).exists
  rw [← hs]
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hx _)))

end

include h in
/-- The compared space contains a full basis of the tensor module. -/
public theorem basis [FiniteDimensional k K] [Infinite E] {I : Type} [Finite I]
    (b : Basis I E V) :
    ∃ b' : Basis I (E ⊗[k] A) (PT k E V A), ∀ i, b' i ∈ D := by
  classical
  let := Fintype.ofFinite I
  have := h.nontrivial
  have : IsArtinianRing (E ⊗[k] K) := IsArtinianRing.of_finite E _
  let := ι.toAlgebra
  let C (L : A →ₗ[K] K) := (L.restrictScalars k).baseChange E
  have : Nontrivial (E ⊗[k] A) := by
    refine ⟨(1 : E) ⊗ₜ[k] (1 : A), 0, fun eq => ?_⟩
    have := congrArg (PT.lid k E A).symm eq
    simp at this
  refine PeriodAux.coefficient_basis (j(ι)).toRingHom (fun L => C L)
    (map_proper (A := A)) (detect (A := A)) (b.baseChange _) D h.span ?_
  intro L
  exact h.op_tensor (L.restrictScalars k) (fun c a => map_smul L c a)

/-- Inclusion of the tensor product with the constants. -/
public theorem map_injective [Nontrivial A] :
    Function.Injective (j(ι) : E ⊗[k] K →ₐ[E] E ⊗[k] A) :=
  Flat.lTensor_preserves_injective_linearMap (M := E) ι.toLinearMap ι.injective

include h in
/-- In frame coordinates, the compared space is freely generated over E⊗K. -/
public theorem coordinates {I : Type} [Fintype I]
    (b : Basis I (E ⊗[k] A) (PT k E V A)) (hb : ∀ i, b i ∈ D) :
    ∃ e : (I → E ⊗[k] K) ≃ₗ[E] D,
      ∀ v, (e v : PT k E V A) = ∑ i, j(ι) (v i) • b i := by
  let f := (b.equivFun.symm.toLinearMap.restrictScalars E).comp
    ((j(ι)).toLinearMap.compLeft I)
  have hf (v) : f v = ∑ i, j(ι) (v i) • b i :=
    b.equivFun_symm_apply (fun i => j(ι) (v i))
  let g := f.codRestrict D fun v => (hf v).symm ▸ D.sum_mem (fun i _ => h.smul (v i) (hb i))
  have := h.nontrivial
  have hi : Function.Injective g := by
    intro x y e
    have he : (fun i => j(ι) (x i)) = (fun i => j(ι) (y i)) :=
      b.equivFun.symm.injective (congrArg Subtype.val e)
    exact funext fun i => map_injective (congrFun he i)
  have hs : Function.Surjective g := by
    let := ι.toAlgebra
    obtain ⟨L, hL⟩ := PeriodAux.exists_linear_one K A
    let C := (L.restrictScalars k).baseChange E
    have hC : C 1 = 1 := by
      rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul,
        LinearMap.restrictScalars_apply, hL]
      rfl
    obtain ⟨P, hP⟩ := h.op_tensor (L.restrictScalars k) (fun c a => map_smul L c a)
    intro x
    obtain ⟨v, hv⟩ := b.equivFun.symm.surjective (x : PT k E V A)
    have he := congrArg P hv
    rw [Basis.equivFun_symm_apply, map_sum] at he
    refine ⟨fun i => C (v i), Subtype.ext ?_⟩
    change f (fun i => C (v i)) = _
    rw [hf]
    have hx := hP 1 x x.prop
    rw [hC, map_one, one_smul] at hx
    exact (Finset.sum_congr rfl (fun i _ => (hP (v i) _ (hb i)).symm)).trans (he.trans hx)
  exact ⟨LinearEquiv.ofBijective g ⟨hi, hs⟩, hf⟩

include h in
public theorem dimension [FiniteDimensional k K] [Infinite E] [FiniteDimensional E V] :
    FiniteDimensional E D ∧ finrank E D = finrank k K * finrank E V := by
  obtain ⟨b, hb⟩ := h.basis (finBasis E V)
  obtain ⟨e, -⟩ := h.coordinates b hb
  refine ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective, ?_⟩
  rw [← e.finrank_eq, finrank_pi_fintype]
  simp [mul_comm]

end PT.Comparison

namespace FRep.Admissible

variable {G : Type} [Group G] {σ : Representation k G A} {X : FRep E G} {ι : K →ₐ[k] A}

public theorem comparison (hx : X.Admissible σ) (h : RegularAction σ ι) :
    PT.Comparison ι (X.periods σ) where
  nontrivial := by have := h.domain; infer_instance
  span := hx
  const c _ := h.rmul_mem_periods X (h.fixed c)
  op L hL := by
    let := ι.toAlgebra
    let L' : A →ₗ[K] K :=
      ⟨L.toAddHom, fun c a => hL c a⟩
    exact ⟨RegularAction.operator (K := K) h X L', fun a _ hy =>
      RegularAction.operator_apply (K := K) h X L' hy a⟩

public theorem frame [FiniteDimensional k K] [Infinite E] {I : Type} [Finite I]
    (hx : X.Admissible σ) (h : RegularAction σ ι) (b : Basis I E X) :
    Nonempty (X.Frame σ I) := by
  obtain ⟨b', hb'⟩ := (hx.comparison h).basis b
  exact ⟨⟨b', hb'⟩⟩

end FRep.Admissible
end OAI.NumberTheory.Langlands
