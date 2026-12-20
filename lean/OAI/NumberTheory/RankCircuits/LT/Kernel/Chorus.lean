module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open Filter Topology
open scoped InnerProductSpace

variable {E H J : Type} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Module Module.End

/-- Minimal stable subspace gives a common eigenvector. -/
private lemma common {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (ne : ∃ x ∈ W, x ≠ 0)
    (stable : ∀ i ∈ S, ∀ x ∈ W, B i x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i ∈ S, ∃ c : ℂ, B i x = c • x := by
  let candidates : Set (Submodule ℂ E) :=
    {M | M ≤ W ∧ (∃ x ∈ M, x ≠ 0) ∧ ∀ i ∈ S, ∀ x ∈ M, B i x ∈ M}
  obtain ⟨M,⟨sub,⟨x,hx,nx⟩,st⟩,minimal⟩ :=
    (measure (fun M : Submodule ℂ E => finrank ℂ M)).wf.has_min candidates
      ⟨W,le_rfl,ne,stable⟩
  have := Submodule.finiteDimensional_of_le sub
  have : Nontrivial M := ⟨⟨⟨x,hx⟩, 0, fun e => nx (congrArg Subtype.val e)⟩⟩
  refine ⟨x, sub hx, nx, fun i hi => ?_⟩
  let A : End ℂ M := (B i).restrict (fun {y} => st i hi y)
  obtain ⟨c,hc⟩ := exists_eigenvalue A
  obtain ⟨z,hz,nz⟩ := hc.exists_hasEigenvector
  let N := M ⊓ eigenspace (B i) c
  have candidate : N ∈ candidates := by
    refine ⟨inf_le_left.trans sub,
      ⟨z, ⟨z.2, mem_eigenspace_iff.mpr
        (congrArg Subtype.val (mem_eigenspace_iff.mp hz))⟩, fun e => nz (Subtype.ext e)⟩,
      fun j hj y hy => ⟨st j hj y hy.1, mem_eigenspace_iff.mpr ?_⟩⟩
    rw [comm i hi j hj, mem_eigenspace_iff.mp hy.2, map_smul]
  have eqn : N = M := Submodule.eq_of_le_of_finrank_le inf_le_left
    (le_of_not_gt (minimal N candidate))
  exact ⟨c, mem_eigenspace_iff.mp (show x ∈ N from eqn.symm ▸ hx).2⟩

/-- Orthonormal joint eigenfamily lifting through L and seeing P fully. -/
structure Chorus (L : E →ₗ[ℂ] H) (B : J → End ℂ E) (S : Set J) (P : H →L[ℂ] H) where
  I : Type
  v : I → E
  orth : Orthonormal ℂ (fun i => L (v i))
  sing (i) (j : J) (h : j ∈ S) : ∃ c : ℂ, B j (v i) = c • v i
  live (i) : P (L (v i)) ≠ 0
  full (x : H) (h : ∀ i, ⟪L (v i), x⟫_ℂ = 0) : P x = 0

private lemma maximal_family {α : Type} (U : Set α) (rel : α → α → Prop) :
    ∃ s ⊆ U, s.Pairwise rel ∧
      ∀ x ∈ U, (∀ y ∈ s, rel x y ∧ rel y x) → x ∈ s := by
  obtain ⟨s,⟨sub,pw⟩,h⟩ := zorn_subset {s | s ⊆ U ∧ s.Pairwise rel} (by
    intro c sub chain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset (fun _ h => (sub h).1), ?_⟩,
      fun _ h => Set.subset_sUnion_of_mem h⟩
    rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ ne
    obtain st | ts := chain.total hs ht
    · exact (sub ht).2 (st hx) hy ne
    · exact (sub hs).2 hx (ts hy) ne)
  refine ⟨s,sub,pw,fun x hx e =>
    h ⟨Set.insert_subset hx sub, pw.insert (fun y hy _ => e y hy)⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _)⟩

/-- Build a chorus when the compact symmetric operator P sends H into
the lift, and on the lift comes from one of our commuting operators. -/
lemma chorus {L : E →ₗ[ℂ] H} (inj : Function.Injective L)
    {P : H →L[ℂ] H} (compact : IsCompactOperator P) (symm : P.IsSymmetric)
    (rg : ∀ y, ∃ x, L x = P y)
    {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (adj : ∀ i ∈ S, ∃ j ∈ S, ∀ x y,
      ⟪L x, L (B i y)⟫_ℂ = ⟪L (B j x), L y⟫_ℂ)
    {p : J} (pm : p ∈ S) (pull : ∀ x, P (L x) = L (B p x)) :
    Nonempty (Chorus L B S P) := by
  let U := {x : E | ‖L x‖ = 1 ∧ P (L x) ≠ 0 ∧ ∀ i ∈ S, ∃ c : ℂ, B i x = c • x}
  obtain ⟨s,u,orth,maximal⟩ := maximal_family U (fun x y => ⟪L x,L y⟫_ℂ = 0)
  refine ⟨s, Subtype.val,
    ⟨fun x => (u x.2).1, fun x y ne => orth x.2 y.2 (fun e => ne (Subtype.ext e))⟩,
    fun x => (u x.2).2.2, fun x => (u x.2).2.1, ?_⟩

  -- Restrict to the perpendicular. Only need exclude nonzero eigenvalues there.
  let V := ⨅ x : s, (ℂ ∙ L x.val)ᗮ
  have mem y : y ∈ V ↔ ∀ x : s, ⟪L x.val, y⟫_ℂ = 0 := by
    simp [V, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have cl : IsClosed (V : Set H) := by
    simp only [V, Submodule.coe_iInf]
    exact isClosed_iInter fun _ => Submodule.isClosed_orthogonal _
  have := cl.completeSpace_coe
  have stable y (hy : y ∈ V) : P y ∈ V := by
    refine (mem _).mpr fun x => ?_
    obtain ⟨c,e⟩ := (u x.2).2.2 p pm
    calc
      _ = ⟪P (L x.val), y⟫_ℂ := (symm _ _).symm
      _ = 0 := by rw [pull, e, map_smul, inner_smul_left, (mem _).mp hy x, mul_zero]
  let T := P.restrict stable
  have ct : IsCompactOperator T :=
    IsCompactOperator.restrict (f := P.toLinearMap) compact stable cl
  have st : T.IsSymmetric := fun x y => symm x.val y.val
  suffices T = 0 by
    intro y hy
    exact congrArg Subtype.val (DFunLike.congr_fun this ⟨y,(mem _).mpr hy⟩)
  apply (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ct st).mp
  intro μ hμ
  by_contra nz

  -- Pull back this eigenspace; finite, stable and nonzero.
  let R := eigenspace P.toLinearMap μ
  let W := (V ⊓ R).comap L
  have memR z : z ∈ R ↔ P z = μ • z := mem_eigenspace_iff
  have : FiniteDimensional ℂ R :=
    ContinuousLinearMap.finite_dimensional_eigenspace compact μ nz
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective
      (L.restrict (p := W) (q := R) (fun _ hx => hx.2))
      (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)))
  have stableW i (hi : i ∈ S) x (hx : x ∈ W) : B i x ∈ W := by
    refine ⟨(mem _).mpr (fun y => ?_), (memR _).mpr ?_⟩
    · obtain ⟨j,hj,a⟩ := adj i hi
      obtain ⟨c,e⟩ := (u y.2).2.2 j hj
      rw [a,e,map_smul,inner_smul_left,(mem _).mp hx.1 y,mul_zero]
    · have eigen : B p x = μ • x := inj (by
        rw [← pull,map_smul]
        exact (memR _).mp hx.2)
      rw [pull, comm p pm i hi, eigen, map_smul, map_smul]
  have nonzero : ∃ x ∈ W, x ≠ 0 := by
    obtain ⟨y,ym,yn⟩ := hμ.exists_hasEigenvector
    have e : P y.val = μ • y.val :=
      congrArg Subtype.val (mem_eigenspace_iff.mp ym)
    obtain ⟨x,hx⟩ := rg y.val
    rw [e] at hx
    refine ⟨x,⟨hx.symm ▸ V.smul_mem μ y.2, hx.symm ▸ R.smul_mem μ ((memR _).mpr e)⟩, ?_⟩
    intro xe
    rw [xe, map_zero] at hx
    exact yn (Subtype.ext ((smul_eq_zero.mp hx.symm).resolve_left nz))

  -- A unit joint eigenvector would contradict maximality.
  obtain ⟨x,xm,xn,eigen⟩ := common comm W nonzero stableW
  let c := (‖L x‖ : ℂ)⁻¹
  let w := c • x
  have wm : w ∈ W := W.smul_mem _ xm
  have unit : ‖L w‖ = 1 := by
    have lx : L x ≠ 0 := (map_ne_zero_iff L inj).mpr xn
    simp [w,c,norm_smul,lx]
  have wn : L w ≠ 0 := norm_ne_zero_iff.mp (unit.symm ▸ one_ne_zero)
  have ort y (hy : y ∈ s) : ⟪L y,L w⟫_ℂ = 0 := (mem _).mp wm.1 ⟨y,hy⟩
  have ws : w ∈ s := by
    refine maximal w ⟨unit, ?_, fun i hi => ?_⟩
      (fun y hy => ⟨inner_eq_zero_symm.mp (ort y hy), ort y hy⟩)
    · rw [(memR _).mp wm.2]; exact smul_ne_zero nz wn
    · obtain ⟨b,e⟩ := eigen i hi
      exact ⟨b, by unfold w; rw [map_smul,e,smul_comm]⟩
  exact wn (inner_self_eq_zero.mp (ort w ws))

/-- Parseval when y pairs to zero against the perpendicular. -/
lemma listen_sum {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (h : ∀ z, (∀ i, ⟪v i,z⟫_ℂ = 0) → ⟪y,z⟫_ℂ = 0) :
    HasSum (fun i => ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ) ⟪x,y⟫_ℂ := by
  let a i := ⟪v i,x⟫_ℂ
  obtain ⟨w,sum⟩ : Summable (fun i => a i • v i) :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
      (hv.inner_products_summable x)
  have hw : ⟪x,y⟫_ℂ = ⟪w,y⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    refine inner_eq_zero_symm.mp (h (x-w) (fun i => ?_))
    rw [inner_sub_right, sub_eq_zero]
    have t := ((show Continuous (fun z => ⟪v i,z⟫_ℂ) by fun_prop).tendsto w).comp sum
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact (hv.inner_right_sum a hs).symm
  rw [hw]
  have t := ((show Continuous (fun z => ⟪z,y⟫_ℂ) by fun_prop).tendsto w).comp sum
  simp only [Function.comp_def,sum_inner,inner_smul_left,a,inner_conj_symm] at t
  exact t

omit [CompleteSpace H] in
lemma listen_bound {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (s : Finset J) :
    ‖∑ i ∈ s, ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  calc
    _ ≤ ∑ i ∈ s, (‖⟪v i,x⟫_ℂ‖^2 + ‖⟪v i,y⟫_ℂ‖^2) := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [norm_mul, norm_inner_symm]
      nlinarith [sq_nonneg (‖⟪v i,x⟫_ℂ‖ - ‖⟪v i,y⟫_ℂ‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hv.sum_inner_products_le x) (hv.sum_inner_products_le y)

omit [CompleteSpace H] in
lemma listen_countable {v : J → H} (hv : Orthonormal ℂ v)
    {X : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {f : X → H} (c : Continuous f) (detect : ∀ i, ¬ ∀ x, ⟪f x, v i⟫_ℂ = 0) :
    Countable J := by
  obtain ⟨s,cs,dense⟩ := TopologicalSpace.exists_countable_dense X
  let g i x := ‖⟪v i, f x⟫_ℂ‖^2
  have cover := cs.biUnion (t := fun x _ => Function.support (fun i => g i x))
    (fun x _ => (hv.inner_products_summable (f x)).countable_support)
  apply Set.countable_univ_iff.mp
  refine cover.mono (fun i _ => ?_)
  by_contra e
  apply detect i
  intro x
  refine inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  have cl : IsClosed {z | g i z = 0} := isClosed_eq (by unfold g; fun_prop) continuous_const
  exact cl.closure_subset (closure_mono
    (fun y hy => not_ne_iff.mp (fun ne => e (Set.mem_iUnion₂.mpr ⟨y,hy,ne⟩)))
    (dense x))

end OAI.NumberTheory.RankCircuits.LT.Kernel
