module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveragingNormal

/-!
# Averaging functions with finite slash orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular CongruenceSubgroup Filter
open scoped MatrixGroups

namespace Classicality.Recognize

local notation "SLZ" => SL(2, ℤ)
local notation "κ" => (2 : ℤ)

def stab (f : ℍ → ℂ) : Subgroup SLZ := (stabilizer κ f).comap qsl

variable {f : ℍ → ℂ}

theorem mem_stab {γ : SLZ} : γ ∈ stab f ↔ f ∣[κ] γ = f := by
  rw [← slash_qsl]; rfl

def FiniteSlash (f : ℍ → ℂ) : Prop :=
  (Set.range fun γ : SLZ => f ∣[κ] γ).Finite

theorem FiniteSlash.sl (h : FiniteSlash f) (γ : SLZ) : FiniteSlash (f ∣[κ] γ) :=
  h.subset (by rintro _ ⟨δ,rfl⟩; exact ⟨γ*δ,SlashAction.slash_mul ..⟩)

theorem FiniteSlash.rat (h : FiniteSlash f) (x : G) : FiniteSlash (f ∣[κ] x) := by
  obtain ⟨M,hM,deep⟩ := exists_deeper 1 x
  let op (s : SLZ ⧸ Γ(M)) (g : ℍ → ℂ) := (g ∣[κ] x) ∣[κ] s.out⁻¹
  refine (Set.finite_iUnion (fun s => h.image (op s))).subset ?_
  rintro _ ⟨γ,rfl⟩
  let s : SLZ ⧸ Γ(M) := ↑(γ⁻¹)
  obtain ⟨δ,_,e⟩ := deep (γ * s.out) (by
    rw [← inv_inv γ]
    exact QuotientGroup.eq.mp s.out_eq.symm)
  refine Set.mem_iUnion.mpr ⟨s,_,⟨δ,rfl⟩,?_⟩
  unfold op
  beta_reduce
  rw [← slash_qsl _ f δ, ← SlashAction.slash_mul, ← e, SlashAction.slash_mul, slash_qsl,
    ← SlashAction.slash_mul, mul_inv_cancel_right]

theorem FiniteSlash.finiteIndex (h : FiniteSlash f) : (stab f).FiniteIndex := by
  have := h.to_subtype
  let j (x : SLZ ⧸ stab f) : Set.range (fun γ : SLZ => f ∣[κ] γ) := ⟨_,x.out⁻¹,rfl⟩
  have : Finite (SLZ ⧸ stab f) := by
    apply Finite.of_injective j
    intro a b hab
    replace hab : f ∣[κ] a.out⁻¹ = f ∣[κ] b.out⁻¹ := congrArg Subtype.val hab
    rw [← a.out_eq, ← b.out_eq, QuotientGroup.eq, mem_stab,
      SlashAction.slash_mul, hab, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  exact ⟨Nat.card_pos.ne'⟩

private def V : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | FiniteSlash f}
  zero_mem' := by change FiniteSlash 0; simp [FiniteSlash, SlashAction.zero_slash]
  add_mem' {f g} hf hg := by
    change FiniteSlash _ at *
    refine (hf.image2 (· + ·) hg).subset ?_
    rintro _ ⟨γ,rfl⟩
    exact ⟨_,⟨γ,rfl⟩,_,⟨γ,rfl⟩,(SlashAction.add_slash ..).symm⟩
  smul_mem' c f hf := by
    change FiniteSlash _ at *
    exact (hf.image (c • ·)).subset (by
      rintro _ ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,(SL_smul_slash ..).symm⟩)

private def ρ : Representation ℂ SLZ V where
  toFun γ := {
    toFun := fun x => ⟨_,FiniteSlash.sl x.property γ⁻¹⟩
    map_add' := fun _ _ => Subtype.ext (SlashAction.add_slash ..)
    map_smul' := fun _ _ => Subtype.ext (SL_smul_slash ..)
  }
  map_one' := LinearMap.ext fun x => Subtype.ext
    (show x.val ∣[κ] (1:SLZ)⁻¹ = x.val by rw [inv_one, SlashAction.slash_one])
  map_mul' γ δ := LinearMap.ext fun x => Subtype.ext
    (show x.val ∣[κ] (γ*δ)⁻¹ = _ by rw [mul_inv_rev, SlashAction.slash_mul]; rfl)

theorem average (H : Subgroup SLZ) [H.Normal] :
    ∃ P : Module.End ℂ (ℍ → ℂ),
      ∀ f, FiniteSlash f →
        (H ≤ stab f → P f = f) ∧
        (∀ γ ∈ H, P (f ∣[κ] γ) = P f) ∧
        (∀ γ ∈ stab f, γ ∈ stab (P f)) := by
  have hv : Representation.HasAvg (ρ.comp H.subtype) := by
    apply Representation.hasAvg_of_finite
    intro x
    have := FiniteSlash.finiteIndex x.property
    let K := (stab x.val).normalCore.subgroupOf H
    have h : K.index ≠ 0 := Subgroup.finiteIndex_iff.mp inferInstance
    refine ⟨K, inferInstance, h, isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h),
      fun γ hγ => Subtype.ext (mem_stab.mp (inv_mem ((stab _).normalCore_le hγ)))⟩
  obtain ⟨P,e⟩ := (V.subtype.comp (Representation.avgEnd (ρ.comp H.subtype))).exists_extend
  refine ⟨P, fun f hf => ?_⟩
  have ep (x : V) : P x.val = ((Representation.avgEnd (ρ.comp H.subtype)) x).val :=
    LinearMap.congr_fun e x
  let x : V := ⟨f,hf⟩
  change (H ≤ stab x.val → _) ∧ _ ∧ _
  constructor
  · intro h
    exact (ep x).trans (congrArg Subtype.val
      (hv.avgEnd_of_mem x fun γ => Subtype.ext (mem_stab.mp (inv_mem (h γ.property)))))

  have act (γ : SLZ) (y : V) : (ρ γ⁻¹ y).val = y.val ∣[κ] γ := by
    change y.val ∣[κ] _ = _
    rw [inv_inv]
  constructor
  · intro γ hγ
    rw [show f = x.val from rfl, ← act, ep, ep]
    exact congrArg Subtype.val (hv.avgEnd_self ⟨_,inv_mem hγ⟩ x)
  · intro γ hγ
    have hx : ρ γ⁻¹ x = x := Subtype.ext ((act ..).trans (mem_stab.mp hγ))
    rw [mem_stab, show f = x.val from rfl, ep, ← act, hv.avg_comm, hx]

end Classicality.Recognize
end OAI.NumberTheory.Transcendence.Modularity
