module

public import OAI.NumberTheory.ShaAV.Selmer.Prufer
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Rank calculations for descent

Let `S` be an abelian group and let `K : ℚ_p/ℤ_p ⊗ M → S` be an injection
with finite cokernel. We show:

* Its range is the largest divisible subgroup of S.
* If `M` is a finitely generated abelian group, then S has corank equal to
  the rank of M.
* For such M, the rational Tate module of S identifies canonically with ℚ_p ⊗ M,
  equivariantly for any endomorphisms intertwined by K.

This uses lifts of a basis of M modulo torsion. The resulting
identification does not depend on the basis: it sends `m` to the Tate
vector `d ↦ K(d ⊗ m)`.

Writing D = ℚ_p/ℤ_p, we pair T_p(S) with Hom(S,D) to ℤ_p via composition.
Given lifts xᵢ of a basis, choose dual characters ψᵢ on S extending the
corresponding coordinate maps on D ⊗ M. The xᵢ give a basis of T_p(S), by
duality with ψᵢ and the fact that each map from D lands in the divisible
part. Pairing with this basis gives a surjection Hom(S,D) → ℤ_p^r by the
existence of the duals, with kernel annihilator of the divisible part,
therefore torsion. This gives the corank. Finally, since xᵢ span ℚ_p ⊗ M,
the map from ℚ_p ⊗ M to V_p(S) sends a spanning family to a basis and so
is bijective.
-/

public section

noncomputable section

namespace SAV.Selmer

open scoped TensorProduct
open Function

variable {p : ℕ} [Fact p.Prime]
variable {M S : Type} [AddCommGroup M] [AddCommGroup S]

local instance : DivisibleBy (QpZp p) ℤ :=
  (integers p).mkQ_surjective.divisibleBy _ (fun _ _ => map_zsmul _ _ _)

local instance : DivisibleBy (QpZp p ⊗[ℤ] M) ℤ := by
  refine divisibleByOfSMulRightSurj _ _ ?_
  intro n hn x
  induction x with
  | add _ _ ix iy =>
      obtain ⟨u, rfl⟩ := ix
      obtain ⟨v, rfl⟩ := iy
      exact ⟨_, smul_add n u v⟩
  | tmul d x =>
      obtain ⟨y, rfl⟩ := DivisibleBy.surjective_smul _ _ hn d
      exact ⟨_, TensorProduct.smul_tmul' n y x⟩

private theorem divisible_range [DivisibleBy M ℤ] (f : M →+ S) :
    IsDivisible f.range := by
  rintro n hn _ ⟨m, rfl⟩
  obtain ⟨m, rfl⟩ := DivisibleBy.surjective_smul _ _ (Nat.cast_ne_zero.mpr hn : (n : ℤ) ≠ 0) m
  exact ⟨f m, ⟨_, rfl⟩, by simp⟩

private theorem finite_mul_mem (H : AddSubgroup S) [Finite (S ⧸ H)] (x : S) :
    Nat.card (S ⧸ H) • x ∈ H := by
  letI := Fintype.ofFinite (S ⧸ H)
  rw [Nat.card_eq_fintype_card]
  exact (QuotientAddGroup.eq_zero_iff _).mp (card_nsmul_eq_zero (x := (x : S ⧸ H)))

/-- For any embedding of the predicted divisible part with finite cokernel,
its range is the largest divisible subgroup. -/
theorem greatest_range (K : QpZp p ⊗[ℤ] M →+ S) [Finite (S ⧸ K.range)] :
    IsGreatest {H | IsDivisible H} K.range := by
  refine ⟨divisible_range K, fun H h x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := h (Nat.card (S ⧸ K.range)) Nat.card_pos.ne' _ hx
  exact finite_mul_mem _ _

/-- Lifts of a basis modulo torsion and the corresponding coordinate forms. -/
structure Frame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  r : ℕ
  rank : Module.rank R M = r
  x : Fin r → M
  a : Fin r → M →ₗ[R] R
  ax : ∀ i j, a i (x j) = if i = j then 1 else 0
  expand : ∀ m, m - ∑ i, a i m • x i ∈ Submodule.torsion R M

private theorem exists_frame (R M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] : Nonempty (Frame R M) := by
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := M ⧸ Submodule.torsion R M)
  let π := (Submodule.torsion R M).mkQ
  choose x hx using (fun i => (Submodule.torsion R M).mkQ_surjective (b i))
  change ∀ i, π (x i) = b i at hx
  refine ⟨⟨r, ?_, x, fun i => (b.coord i).comp π, ?_, ?_⟩⟩
  · simpa only [rank_quotient_eq_of_le_torsion le_rfl, Fintype.card_fin] using rank_eq_card_basis b
  · intro i j
    simp [hx, Finsupp.single_apply, eq_comm]
  · intro m
    have he : π (m - ∑ i, (b.repr (π m)) i • x i) = 0 := by
      simp only [map_sub, map_sum, map_smul, hx, b.sum_repr, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mp he

private theorem expand_tensor (F : Frame ℤ M) {D : Type} [AddCommGroup D] [DivisibleBy D ℤ]
    (d : D) (m : M) :
    d ⊗ₜ[ℤ] m = ∑ i, (F.a i m • d) ⊗ₜ[ℤ] F.x i := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp (F.expand m)
  obtain ⟨d, rfl⟩ := DivisibleBy.surjective_smul _ _ (nonZeroDivisors.ne_zero n.property) d
  simp_rw [TensorProduct.smul_tmul (F.a _ m), ← TensorProduct.tmul_sum]
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub, TensorProduct.smul_tmul]
  exact (congrArg _ hn).trans (TensorProduct.tmul_zero _ _)

variable (K : QpZp p ⊗[ℤ] M →+ S)

/-- A "dual basis" of maps to ℚ_p/ℤ_p detecting point coordinates. -/
private theorem exists_duals (hK : Injective K) (F : Frame ℤ M) :
    ∃ ψ : Fin F.r → S →+ QpZp p,
      ∀ i d m, ψ i (K (d ⊗ₜ[ℤ] m)) = F.a i m • d := by
  let g i :=
    (TensorProduct.rid ℤ _).toLinearMap ∘ₗ (F.a i).lTensor (QpZp p)
  choose ψ hψ using fun i =>
    (Module.Baer.of_divisible _).extension_property_addMonoidHom K hK (g i).toAddMonoidHom
  refine ⟨ψ, fun i d m => (DFunLike.congr_fun (hψ i) (d ⊗ₜ[ℤ] m)).trans ?_⟩
  simp [g]

/-- The Tate-dual pairing, characterized by ψ(t(d)) = pair(t,ψ) * d. -/
private def pair (t : Tp p S) (ψ : S →+ QpZp p) : ℤ_[p] :=
  (scalarEquiv p).symm (ψ.comp (Tp.asHom t))

private theorem pair_apply (t : Tp p S) (ψ : S →+ QpZp p) (d : QpZp p) :
    pair t ψ • d = ψ (Tp.asHom t d) := by
  rw [← scalarEquiv_apply, pair, LinearEquiv.apply_symm_apply]
  rfl

private theorem scalar_ext {a b : ℤ_[p]} (h : ∀ d : QpZp p, a • d = b • d) : a = b :=
  scalarHom_injective p (AddMonoidHom.ext h)

private def pairing :
    Tp p S →ₗ[ℤ_[p]] (S →+ QpZp p) →ₗ[ℤ_[p]] ℤ_[p] where
  toFun t := {
    toFun := pair t
    map_add' ψ φ := scalar_ext fun d => by rw [add_smul, pair_apply, pair_apply, pair_apply]; rfl
    map_smul' a ψ := scalar_ext fun d => by
      simp only [RingHom.id_apply, smul_eq_mul, mul_smul, pair_apply]; rfl
  }
  map_add' x y := LinearMap.ext fun ψ => scalar_ext fun d => by
    change pair (x + y) ψ • d = (pair x ψ + pair y ψ) • d
    simp only [add_smul, pair_apply, map_add, AddMonoidHom.add_apply]
  map_smul' a x := LinearMap.ext fun ψ => scalar_ext fun d => by
    change pair (a • x) ψ • d = (a * pair x ψ) • d
    rw [mul_comm, mul_smul, pair_apply, pair_apply, Tp.smul_apply]

private theorem pairing_apply (t : Tp p S) (ψ : S →+ QpZp p) (d : QpZp p) :
    pairing t ψ • d = ψ (Tp.asHom t d) :=
  pair_apply t ψ d

section duals

variable (F : Frame ℤ M) (ψ : Fin F.r → S →+ QpZp p)
  (hψ : ∀ i d m, ψ i (K (d ⊗ₜ[ℤ] m)) = F.a i m • d)
include hψ

private theorem pairing_pointTate (i j : Fin F.r) :
    pairing (pointTate K (F.x j)) (ψ i) = if i = j then 1 else 0 := by
  refine scalar_ext fun d => ?_
  rw [pairing_apply, pointTate, AddEquiv.apply_symm_apply]
  change ψ i (K (d ⊗ₜ[ℤ] F.x j)) = _
  rw [hψ, F.ax]
  split <;> simp

private theorem expand_divisible (s : S) (hs : s ∈ K.range) :
    ∑ i, Tp.asHom (pointTate K (F.x i)) (ψ i s) = s := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | tmul d m =>
      simp_rw [hψ]
      change ∑ i, K ((F.a i m • d) ⊗ₜ[ℤ] F.x i) = _
      rw [← map_sum, ← expand_tensor]

private theorem exists_basisT [Finite (S ⧸ K.range)] :
    ∃ b : Module.Basis (Fin F.r) ℤ_[p] (Tp p S), ∀ i, b i = pointTate K (F.x i) := by
  have hli : LinearIndependent ℤ_[p] (fun i => pointTate K (F.x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (pairing.flip (ψ i)) hc
    rw [map_sum, map_zero] at h
    simpa [pairing_pointTate K F ψ hψ] using h
  refine ⟨Module.Basis.mk hli ?_, fun _ => Module.Basis.mk_apply ..⟩
  intro t _
  have hexp : ∑ i, pairing t (ψ i) • pointTate K (F.x i) = t := by
    refine Tp.asHom.injective (AddMonoidHom.ext fun d => ?_)
    have hs : Tp.asHom t d ∈ K.range :=
      (greatest_range K).2 (divisible_range (Tp.asHom t)) ⟨d, rfl⟩
    let ev : Tp p S →+ S := {
      toFun x := Tp.asHom x d
      map_zero' := rfl
      map_add' _ _ := rfl
    }
    change ev (∑ i, _) = _
    rw [map_sum]
    change ∑ i, Tp.asHom (pairing t (ψ i) • pointTate K (F.x i)) d = _
    simp_rw [Tp.smul_apply, pairing_apply]
    exact expand_divisible K F ψ hψ _ hs
  rw [← hexp]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

private theorem dual_rank [Finite (S ⧸ K.range)] :
    Module.rank ℤ_[p] (S →+ QpZp p) = F.r := by
  let f := LinearMap.pi fun i => pairing (pointTate K (F.x i))
  have surj : Surjective f := by
    intro c
    refine ⟨∑ i, c i • ψ i, funext fun j => ?_⟩
    change pairing _ (∑ i, _) = _
    simp [pairing_pointTate K F ψ hψ]
  have ker : f.ker ≤ Submodule.torsion _ _ := by
    intro φ h
    rw [LinearMap.mem_ker] at h
    have null i : pairing (pointTate K (F.x i)) φ = 0 := congrFun h i
    let n := Nat.card (S ⧸ K.range)
    have hn : (n : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] :=
      mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨n, hn⟩, AddMonoidHom.ext fun s => ?_⟩
    change (n : ℤ_[p]) • φ s = 0
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul,
      ← expand_divisible K F ψ hψ _ (finite_mul_mem _ s), map_sum]
    simp only [← pairing_apply, null, zero_smul, Finset.sum_const_zero]
  rw [← rank_quotient_eq_of_le_torsion ker, (f.quotKerEquivOfSurjective surj).rank_eq,
    rank_fin_fun]

end duals

private theorem pointTate_apply (m : M) (d : QpZp p) :
    Tp.asHom (pointTate K m) d = K (d ⊗ₜ[ℤ] m) :=
  rfl

private def pointTateAdd : M →+ Tp p S where
  toFun := pointTate K
  map_zero' := Tp.asHom.injective (AddMonoidHom.ext fun d => by simp [pointTate_apply])
  map_add' _ _ := Tp.asHom.injective (AddMonoidHom.ext fun _ => by
    simp [pointTate_apply, TensorProduct.tmul_add])

private def pointV : M →ₗ[ℤ] Vp p S :=
  ((TensorProduct.mk ℤ_[p] ℚ_[p] (Tp p S) 1).toAddMonoidHom.comp
    (pointTateAdd K)).toIntLinearMap

/-- The canonical comparison into the rational Tate module, obtained by
sending each point to the corresponding Tate vector. -/
def compareTate : ℚ_[p] ⊗[ℤ] M →ₗ[ℚ_[p]] Vp p S :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton _ _ (pointV K))

theorem compareTate_tmul (q : ℚ_[p]) (m : M) :
    compareTate K (q ⊗ₜ[ℤ] m) = q ⊗ₜ[ℤ_[p]] pointTate K m := by
  rw [compareTate, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply]
  change q • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] pointTate K m) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem bijective_of_basis {R U V I : Type}
    [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) (x : I → U) (b : Module.Basis I R V)
    (he : ∀ i, f (x i) = b i) (hs : ⊤ ≤ Submodule.span R (Set.range x)) :
    Bijective f := by
  have hli : LinearIndependent R x :=
    LinearIndependent.of_comp f ((show f ∘ x = _ from funext he).symm ▸ b.linearIndependent)
  let a := Module.Basis.mk hli hs
  let e := a.equiv b (Equiv.refl _)
  have hef : f = e.toLinearMap := by
    refine a.ext fun i => ?_
    rw [LinearEquiv.coe_coe, a.equiv_apply]
    exact (congrArg f (Module.Basis.mk_apply hli hs i)).trans (he i)
  rw [hef]
  exact e.bijective

/-- Corank calculation for the divisible embedding with finite cokernel. -/
theorem corank_of_embedding (hK : Injective K)
    [Finite (S ⧸ K.range)] [Module.Finite ℤ M] :
    corank p S = Module.rank ℤ M := by
  obtain ⟨F⟩ := exists_frame ℤ M
  obtain ⟨ψ, hψ⟩ := exists_duals K hK F
  exact (dual_rank K F ψ hψ).trans F.rank.symm

/-- Rational Tate module calculation for the divisible embedding with
finite cokernel. -/
theorem bijective_compareTate (hK : Injective K)
    [Finite (S ⧸ K.range)] [Module.Finite ℤ M] :
    Bijective (compareTate K) := by
  obtain ⟨F⟩ := exists_frame ℤ M
  obtain ⟨ψ, hψ⟩ := exists_duals K hK F
  obtain ⟨b, hb⟩ := exists_basisT K F ψ hψ
  refine bijective_of_basis _ (fun i => 1 ⊗ₜ[ℤ] F.x i) (b.baseChange ℚ_[p]) ?_ ?_
  · intro i
    rw [compareTate_tmul, Module.Basis.baseChange_apply, hb]
  · intro t ht
    clear ht
    induction t with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul q m =>
        rw [expand_tensor F q m]
        refine Submodule.sum_mem _ (fun i _ => ?_)
        rw [← mul_one (F.a i m • q), ← smul_eq_mul, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Naturality for a pair of endomorphisms intertwining the embedding. -/
theorem map_compareTate (f : M →+ M) (g : S →+ S)
    (h : ∀ d m, g (K (d ⊗ₜ[ℤ] m)) = K (d ⊗ₜ[ℤ] f m)) (t : ℚ_[p] ⊗[ℤ] M) :
    Vp.map p g (compareTate K t) =
      compareTate K (f.toIntLinearMap.baseChange ℚ_[p] t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul q m =>
      rw [LinearMap.baseChange_tmul, compareTate_tmul, compareTate_tmul, Vp.map,
        LinearMap.baseChange_tmul]
      refine congrArg _ (Tp.asHom.injective (AddMonoidHom.ext fun d => ?_))
      exact h d m

end SAV.Selmer
