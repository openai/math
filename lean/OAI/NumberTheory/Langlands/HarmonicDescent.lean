module

public import OAI.NumberTheory.Langlands.HarmonicInduction
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Restriction and joint multiplicities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace FlowRep

open Representation

variable {G H Δ : Type*} [Group G] [Group H] [Group Δ]
    (i : H →* G) (π : G →* Δ)
    (he : π.ker = i.range) (hs : Function.Surjective π)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (X : Representation ℂ G V) (Y : Representation ℂ G W)

abbrev ResHom := IntertwiningMap (X.comp i) (Y.comp i)

variable {i π X Y}

/-- Restricted intertwining in useful form. -/
theorem res_map (f : ResHom i X Y) {g : G} (hg : g ∈ i.range) (v : V) :
    f (X g v) = Y g (f v) := by
  obtain ⟨a,rfl⟩ := hg
  exact f.isIntertwining _ _ a v

private def act (he : π.ker = i.range) (g : G) (f : ResHom i X Y) : ResHom i X Y :=
  ⟨Y g ∘ₗ f.toLinearMap ∘ₗ X g⁻¹, fun a ↦ LinearMap.ext fun v ↦ by
    change Y g (f (X g⁻¹ (X (i a) v))) = Y (i a) (Y g (f (X g⁻¹ v)))
    have h : g⁻¹ * i a * g ∈ i.range := by
      have h : i a ∈ π.ker := he.symm ▸ (show i a ∈ i.range from ⟨_,rfl⟩)
      rw [← he, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
        MonoidHom.mem_ker.mp h, mul_one, inv_mul_cancel]
    rw [← Module.End.mul_apply, ← map_mul,
      show g⁻¹ * i a = g⁻¹ * i a * g * g⁻¹ by simp,
      map_mul, Module.End.mul_apply, res_map f h,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      ← mul_assoc, mul_inv_cancel_left]⟩

private theorem act_apply (g : G) (f : ResHom i X Y) (v : V) :
    act he g f v = Y g (f (X g⁻¹ v)) := rfl

private def move (he : π.ker = i.range) : Representation ℂ G (ResHom i X Y) where
  toFun g :=
    { toFun := act he g
      map_add' := fun f f' ↦ DFunLike.ext _ _ fun v ↦ map_add (Y g) (f (X g⁻¹ v)) _
      map_smul' := fun r f ↦ DFunLike.ext _ _ fun v ↦ map_smul (Y g) r (f (X g⁻¹ v)) }
  map_one' := by
    refine LinearMap.ext fun f ↦ DFunLike.ext _ _ fun v ↦ ?_
    change act he 1 f v = f v
    rw [act_apply, inv_one, map_one, map_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun f ↦ DFunLike.ext _ _ fun v ↦ ?_
    change act he (g*h) f v = act he g (act he h f) v
    rw [act_apply, act_apply, act_apply, mul_inv_rev, map_mul, map_mul]
    rfl

private theorem move_ker : π.ker ≤ (move (X := X) (Y := Y) he).ker := by
  rw [he]
  rintro g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun f ↦ DFunLike.ext _ _ fun v ↦ ?_
  change act he g f v = f v
  rw [act_apply, res_map f (i.range.inv_mem hg), ← Module.End.mul_apply,
    ← map_mul, mul_inv_cancel, map_one]
  rfl

variable (X Y)

/-- Conjugation action on restricted intertwiners, factored through the quotient. -/
@[no_expose] def desc (he : π.ker = i.range) (hs : Function.Surjective π) :
    Representation ℂ Δ (ResHom i X Y) :=
  (QuotientGroup.lift _ (move he) (move_ker he)).comp
    (QuotientGroup.quotientKerEquivOfSurjective π hs).symm.toMonoidHom

variable {X Y}

theorem desc_apply (g : G) (f : ResHom i X Y) (v : V) :
    desc X Y he hs (π g) f v = Y g (f (X g⁻¹ v)) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hs
  rw [desc, MonoidHom.comp_apply,
    show e.symm.toMonoidHom (π g) = (g : G ⧸ π.ker) from e.symm_apply_apply ↑g]
  exact act_apply he g f v

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {σ : Representation ℂ Δ U}

open scoped _root_.TensorProduct Representation.TensorProduct

private theorem pair_map (f : IntertwiningMap (X.tprod (σ.comp π)) Y) (g : G) (v : V) (u : U) :
    f (X g v ⊗ₜ σ (π g) u) = Y g (f (v ⊗ₜ u)) := by
  rw [← TensorProduct.map_tmul]
  exact f.isIntertwining _ _ g _


private def atRes (he : π.ker = i.range) (f : IntertwiningMap (X.tprod (σ.comp π)) Y) :
    U →ₗ[ℂ] ResHom i X Y where
  toFun u :=
    ⟨(TensorProduct.curry f.toLinearMap).flip u, fun a ↦ LinearMap.ext fun v ↦ by
      change f (X (i a) v ⊗ₜ u) = Y (i a) (f (v ⊗ₜ u))
      have h : π (i a) = 1 :=
        MonoidHom.mem_ker.mp (by rw [he]; exact ⟨_,rfl⟩)
      rw [← pair_map, h, map_one, Module.End.one_apply]⟩
  map_add' _ _ := IntertwiningMap.ext (map_add (TensorProduct.curry _).flip _ _)
  map_smul' _ _ := IntertwiningMap.ext (map_smul (TensorProduct.curry _).flip _ _)

private def jointCurry :
    IntertwiningMap (X.tprod (σ.comp π)) Y →ₗ[ℂ] IntertwiningMap σ (desc X Y he hs) where
  toFun f := ⟨atRes he f, fun d ↦ LinearMap.ext fun u ↦ DFunLike.ext _ _ fun v ↦ by
    obtain ⟨g,rfl⟩ := hs d
    rw [LinearMap.comp_apply, LinearMap.comp_apply, desc_apply]
    change f (v ⊗ₜ σ (π g) u) = Y g (f (X g⁻¹ v ⊗ₜ u))
    rw [← pair_map, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl

private theorem jointCurry_bijective :
    Function.Bijective (jointCurry (X := X) (Y := Y) (σ := σ) he hs) := by
  constructor
  · exact fun _ _ h ↦ IntertwiningMap.ext <| TensorProduct.ext' fun v u ↦
      DFunLike.congr_fun (DFunLike.congr_fun h u) v
  intro f
  let l : V ⊗[ℂ] U →ₗ[ℂ] W :=
    TensorProduct.lift ((IntertwiningMap.toLinearMapl _ _).comp f.toLinearMap).flip
  have hl (v : V) (u : U) : l (v ⊗ₜ u) = f u v := by
    unfold l; rw [TensorProduct.lift.tmul]; rfl
  refine ⟨⟨l, fun g ↦ TensorProduct.ext' fun v u ↦ ?_⟩,
    DFunLike.ext _ _ fun u ↦ DFunLike.ext _ _ fun v ↦ hl v u⟩
  change l (TensorProduct.map (X g) (σ (π g)) (v ⊗ₜ u)) = Y g (l (v ⊗ₜ u))
  rw [TensorProduct.map_tmul, hl, hl, f.isIntertwining, desc_apply,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]


variable (X Y σ)

/-- Joint-multiplicity equivalence (P3 prop:induction). -/
@[no_expose] def joint :
    IntertwiningMap σ (desc X Y he hs) ≃ₗ[ℂ] IntertwiningMap (X.tprod (σ.comp π)) Y :=
  (LinearEquiv.ofBijective _ (jointCurry_bijective he hs)).symm

theorem joint_apply (f : IntertwiningMap σ (desc X Y he hs)) (v : V) (u : U) :
    joint he hs X Y σ f (v ⊗ₜ u) = f u v :=
  DFunLike.congr_fun (DFunLike.congr_fun ((joint he hs X Y σ).symm_apply_apply f) u) v

end FlowRep

namespace Harmonic

open TimeGroup Complex

variable {K Δ : Type*} [Group K] [TopologicalSpace K] [Group Δ] (H : Harmonic K) (d : Fin 3)
    {A B : OpenSubgroup K} {π : TimeGroup A →* Δ} {h : B ≤ A}
    (X : FRep ℂ (TimeGroup A)) (t : ℝ)

def MDesc (he : π.ker = (subincl h).toMonoidHom.range) (hs : Function.Surjective π) :
    Representation ℂ Δ (H.M d B (X.comp (subincl h).toMonoidHom) t) :=
  FlowRep.desc X.ρ (((H.base d).timeTwist (I * t)).resTime A).rep he hs

variable (he : π.ker = (subincl h).toMonoidHom.range) (hs : Function.Surjective π)

theorem MDesc_apply (g : TimeGroup A) (m) (x : X) :
    H.MDesc d X t he hs (π g) m x =
      (((H.base d).timeTwist (I * t)).resTime A).rep g (m (X.ρ g⁻¹ x)) :=
  FlowRep.desc_apply (X := X.ρ)
    (Y := (((H.base d).timeTwist (I * t)).resTime A).rep) he hs g m x

def MJoint (σ : FRep ℂ Δ) :
    σ.ρ.IntertwiningMap (H.MDesc d X t he hs) ≃ₗ[ℂ]
      H.M d A (X.tensor (σ.comp π)) t :=
  FlowRep.joint he hs X.ρ (((H.base d).timeTwist (I * t)).resTime A).rep σ.ρ

end Harmonic

end OAI.NumberTheory.Langlands
