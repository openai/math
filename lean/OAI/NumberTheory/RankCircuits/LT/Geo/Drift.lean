module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


structure Drift (K M : Type) [Field K] [Ring M] [Algebra K M] where
  a : M →ₐ[K] M
  stable : ∀ x y, a x = x → a y - y = x → x = 0

namespace Drift

variable {K M : Type} [Field K] [Ring M] [Algebra K M] (d : Drift K M)

def sub : Module.End K M := d.a.toLinearMap - 1

variable [FiniteDimensional K M]

theorem compl : IsCompl (LinearMap.ker d.sub) (LinearMap.range d.sub) := by
  rw [Submodule.isCompl_iff_disjoint]
  · rw [Submodule.disjoint_def]
    rintro x h ⟨y,e⟩
    exact d.stable _ _ (sub_eq_zero.mp h) e
  · rw [add_comm,LinearMap.finrank_range_add_finrank_ker]

def proj : Module.End K M := Submodule.projection _ _ d.compl

theorem proj_of_fixed {x} (hx : d.a x = x) : d.proj x = x :=
  Submodule.projection_apply_of_mem_left d.compl (sub_eq_zero.mpr hx)

theorem proj_one : d.proj 1 = 1 := d.proj_of_fixed (map_one _)

theorem fixed (x) : d.a (d.proj x) = d.proj x :=
  sub_eq_zero.mp (Submodule.projection_apply_mem d.compl _)

theorem proj_sub (x) : d.proj (d.a x - x) = 0 :=
  Submodule.projection_apply_of_mem_right d.compl ⟨x,rfl⟩

def liftMap (k : ℕ) : Module.End K M := d.sub + k • d.proj

theorem liftMap_apply (k : ℕ) (x) : d.liftMap k x = d.a x - x + k • d.proj x := rfl

def vol (k : ℕ) : K := LinearMap.det (d.liftMap k)

theorem vol_ne_zero [CharZero K] {k} (hk : 0 < k) : d.vol k ≠ 0 := by
  have inj : Function.Injective (d.liftMap k) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    rw [liftMap_apply] at h
    have e := congrArg d.proj h
    rw [map_zero,map_add,d.proj_sub,map_nsmul,d.proj_of_fixed (d.fixed _),zero_add,
      ← Nat.cast_smul_eq_nsmul K] at e
    have ex := (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
    rw [ex,smul_zero,add_zero] at h
    exact (d.proj_of_fixed (sub_eq_zero.mp h)).symm.trans ex
  exact (LinearEquiv.ofBijective (d.liftMap k) ⟨inj,LinearMap.surjective_of_injective inj⟩).isUnit_det'.ne_zero

variable {L N : Type} [Field L] [Ring N] [Algebra L N] [FiniteDimensional L N]
    (e : Drift L N)

theorem map_proj (j : M →+ N) (h : ∀ x, j (d.a x) = e.a (j x)) (x) :
    e.proj (j x) = j (d.proj x) := by
  have f : e.a (j (d.proj x)) = _ := (h _).symm.trans (congrArg j (d.fixed x))
  obtain ⟨y,hy⟩ := Submodule.sub_projection_mem d.compl x
  change d.a y - y = x - d.proj x at hy
  rw [← e.proj_of_fixed f, ← sub_eq_zero, ← map_sub, ← map_sub,
      ← hy, map_sub, h, e.proj_sub]

theorem proj_mul {x} (hx : d.a x = x) (y) : d.proj (x*y) = x*d.proj y :=
  d.map_proj d (AddMonoidHom.mulLeft x) (fun z => by simp [hx]) y

theorem map_vol (i : K →+* L) (j : M →+ N) (h : ∀ x, j (d.a x) = e.a (j x))
    (sm : ∀ (c : K) x, j (c • x) = i c • j x)
    {ι : Type} [Fintype ι] (b : Module.Basis ι K M) (c : Module.Basis ι L N)
    (bas : ∀ t, j (b t) = c t) (k) :
    i (d.vol k) = e.vol k := by
  classical
  have eq (x) : c.equivFun (j x) = fun t => i (b.equivFun x t) := by
    apply c.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply]
    nth_rw 1 [← b.equivFun.symm_apply_apply x]
    simp only [Module.Basis.equivFun_symm_apply,map_sum,sm,bas]
  have cast (x) : j (d.liftMap k x) = e.liftMap k (j x) := by
    rw [liftMap_apply,liftMap_apply,map_add,map_sub,map_nsmul,h,d.map_proj e j h]
  rw [vol,vol, ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, i.map_det]
  congr 1
  ext s t
  rw [RingHom.mapMatrix_apply, Matrix.map_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
      ← bas, ← cast]
  exact congrFun (eq _).symm s

end Drift

end OAI.NumberTheory.RankCircuits.LT.Geo
