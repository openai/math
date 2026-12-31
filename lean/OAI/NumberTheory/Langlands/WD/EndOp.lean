module

public import OAI.NumberTheory.Langlands.WD.Endpoints
import Mathlib.RingTheory.Flat.Basic

/-!
# Operations on endpoints
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (A B : WD k W)
  (f : W' →* W) (hf : Compatible f)
  (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) (a : kˣ) (b : ℤ)

theorem ker_comp : (A.comp f hf).ker = A.ker.comp f := rfl

theorem coinv_comp : (A.comp f hf).coinv = A.coinv.comp f := rfl

theorem ker_twistChar : (A.twistChar χ hχ).ker = A.ker.twist χ := rfl

theorem coinv_twistChar : (A.twistChar χ hχ).coinv = A.coinv.twist χ := by
  apply FRep.ext_action (k := k) (G := W) (V := A.coinv)
  intro g x
  obtain ⟨x, rfl⟩ := A.coinvProjection_surjective x
  exact map_smul A.coinvProjection (χ g) (A.r.ρ g x)

theorem ker_unram : (A.unram a).ker = A.ker.unram a := rfl

theorem coinv_unram : (A.unram a).coinv = A.coinv.unram a := A.coinv_twistChar ..

theorem ker_tate : (A.tate b).ker = A.ker.tateWeil b := rfl

theorem coinv_tate : (A.tate b).coinv = A.coinv.tateWeil b := A.coinv_unram ..

theorem ker_ofZero (X : FRep k W) (h : X.OpenKer) : (ofZero X h).ker.Iso X :=
  (ofZero X h).ker_of_N_eq_zero rfl

theorem coinv_ofZero (X : FRep k W) (h : X.OpenKer) : (ofZero X h).coinv.Iso X :=
  (ofZero X h).coinv_of_N_eq_zero rfl

variable {a' : k}

theorem ker_scale (ha : a' ≠ 0) : (A.scale a').ker = A.ker := by
  have he : (A.scale a').kerSub = A.kerSub := by
    apply SetLike.ext
    intro x
    rw [mem_kerSub, mem_kerSub, N_scale, LinearMap.smul_apply, smul_eq_zero]
    exact or_iff_right ha
  exact congrArg A.r.sub he

theorem coinv_scale (ha : a' ≠ 0) : (A.scale a').coinv = A.coinv := by
  have he : (A.scale a').rangeSub = A.rangeSub := by
    apply SetLike.ext
    intro x
    rw [mem_rangeSub, mem_rangeSub, N_scale]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨a' • y, map_smul ..⟩
    · rintro ⟨y, rfl⟩
      exact ⟨a'⁻¹ • y, by rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ ha]⟩
  exact congrArg A.r.quot he

/-! ### Duality -/

/-- Functionals on the cokernel are the kernel for the dual. -/
def dualCoinvEquiv : A.coinv.dual.Equiv A.dual.ker :=
  let f := A.coinvProjection.dualMap
  have hf (z : A.coinv.dual) : A.dual.N (f z) = 0 := dual_ext A fun x => by
    change - A.coinv.pair z (A.coinvProjection (A.N x)) = 0
    rw [coinvProjection_N, map_zero, neg_zero]
  (A.dual.liftKer f hf).ofBijective (by
    constructor
    · intro z w he
      have : f z = f w := congrArg Subtype.val he
      exact LinearMap.dualMap_injective_of_surjective
        (f := A.coinvProjection.toLinearMap) A.coinvProjection_surjective this
    · intro z
      have h : A.rangeSub.toSubmodule ≤ LinearMap.ker (A.pair z.val) := by
        rintro _ ⟨x, rfl⟩
        change A.pair z.val (A.N x) = 0
        rw [← neg_eq_zero, ← pair_N, show A.dual.N z.val = 0 from z.property]
        rfl
      exact ⟨A.rangeSub.toSubmodule.liftQ _ h, Subtype.ext (dual_ext _ fun _ => rfl)⟩)

@[simp] theorem dualCoinvEquiv_apply (z : A.coinv.dual) (x : A) :
    A.pair (A.dualCoinvEquiv z).val x = A.coinv.pair z (A.coinvProjection x) := rfl

theorem ker_dual : A.dual.ker.Iso A.coinv.dual := A.dualCoinvEquiv.iso.symm

theorem coinv_dual : A.dual.coinv.Iso A.ker.dual :=
  A.dual.coinv.dual_dual.symm.trans (A.dual.ker_dual.symm.trans A.dual_dual.ker).dual

/-! ### Sums -/

def kerProd : (A.prod B).ker.Equiv (A.ker.prod B.ker) :=
  ((A.fst B).mapKer.prod (A.snd B).mapKer).ofBijective (by
    constructor
    · intro x y he
      exact Subtype.ext (congrArg (fun z : A.ker.prod B.ker => (z.1.val, z.2.val)) he)
    · rintro ⟨x, y⟩
      exact ⟨⟨(x.val, y.val), Prod.ext x.property y.property⟩, rfl⟩)

theorem ker_prod : (A.prod B).ker.Iso (A.ker.prod B.ker) := (A.kerProd B).iso

def coinvProd : (A.prod B).coinv.Equiv (A.coinv.prod B.coinv) := by
  let f : (A.prod B).coinv.Hom (A.coinv.prod B.coinv) :=
    (A.fst B).mapCoinv.prod (A.snd B).mapCoinv
  refine f.ofBijective (f.bijective_of_surjective_of_dim ?_ ?_)
  · rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := A.coinvProjection_surjective x
    obtain ⟨y, rfl⟩ := B.coinvProjection_surjective y
    exact ⟨(A.prod B).coinvProjection (x, y), rfl⟩
  · rw [← dim_ker, (A.ker_prod B).dim, FRep.dim_prod, FRep.dim_prod, dim_ker, dim_ker]

theorem coinv_prod : (A.prod B).coinv.Iso (A.coinv.prod B.coinv) := (A.coinvProd B).iso

@[simp] theorem coinvProd_apply (x : A.prod B) :
    A.coinvProd B ((A.prod B).coinvProjection x) =
      (A.coinvProjection x.1, B.coinvProjection x.2) := rfl

/-! ### Tensoring with a zero-monodromy pair -/

def kerEquiv {X : FRep k W} (i : X.Hom A.r) (hi : Function.Injective i)
    (he : Function.Exact i A.N) : X.Equiv A.ker :=
  (A.liftKer i he.apply_apply_eq_zero).ofBijective
    ⟨fun _ _ h => hi (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := (he y.val).mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

def coinvEquiv {X : FRep k W} (p : A.r.Hom X) (hp : Function.Surjective p)
    (he : Function.Exact A.N p) : A.coinv.Equiv X :=
  p.quotEquiv A.rangeSub (SetLike.ext fun x => he x) hp

theorem exact_ker : Function.Exact A.kerInclusion.toLinearMap A.N :=
  fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

theorem exact_coinv : Function.Exact A.N A.coinvProjection.toLinearMap :=
  A.coinvProjection_eq_zero

theorem N_tensor_right (h : B.N = 0) : (A.tensor B).N = A.N.rTensor B := by
  rw [N_tensor, h]; simp

theorem ker_tensor_right (h : B.N = 0) : (A.tensor B).ker.Iso (A.ker.tensor B.r) := by
  symm
  refine ⟨(A.tensor B).kerEquiv (A.kerInclusion.tensorMap B.r.idHom)
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B) A.kerInclusion.toLinearMap
      A.kerInclusion_injective) ?_⟩
  rw [N_tensor_right A B h]
  exact Module.Flat.rTensor_exact B A.exact_ker

theorem coinv_tensor_right (h : B.N = 0) : (A.tensor B).coinv.Iso (A.coinv.tensor B.r) := by
  refine ⟨(A.tensor B).coinvEquiv (A.coinvProjection.tensorMap B.r.idHom)
    (LinearMap.rTensor_surjective B (g := A.coinvProjection.toLinearMap)
      A.coinvProjection_surjective) ?_⟩
  rw [N_tensor_right A B h]
  exact Module.Flat.rTensor_exact B A.exact_coinv

theorem ker_tensor_left (h : A.N = 0) : (A.tensor B).ker.Iso (A.r.tensor B.ker) :=
  (A.tensor_comm B).ker.trans ((B.ker_tensor_right A h).trans (FRep.tensor_comm ..))

theorem coinv_tensor_left (h : A.N = 0) : (A.tensor B).coinv.Iso (A.r.tensor B.coinv) :=
  (A.tensor_comm B).coinv.trans ((B.coinv_tensor_right A h).trans (FRep.tensor_comm ..))

end OAI.NumberTheory.Langlands.WD
