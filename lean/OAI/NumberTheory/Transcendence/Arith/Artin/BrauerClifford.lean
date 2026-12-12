module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerSylow
public import OAI.NumberTheory.Transcendence.Arith.Artin.Line

/-!
# Clifford theory of weights

A primitive irreducible representation restricts to scalars
on any abelian normal subgroup.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin
open Arith Subgroup Representation

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (A : Artin qbar G)
  (N : Subgroup G) [N.Normal] (χ : CFT.Char N)

def Primitive : Prop :=
  ∀ H : Subgroup G, center G ≤ H → ∀ W : Artin qbar H,
    A.character = W.pushSub.character → H = ⊤

namespace Clifford

local instance action : MulAction G (CFT.Char N) where
  smul g ψ := ψ.comp (MulAut.conjNormal g⁻¹).toMonoidHom continuous_of_discreteTopology
  one_smul ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by change (MulAut.conjNormal (1:G)⁻¹) x = x; rw [inv_one,map_one]; rfl)
  mul_smul g t ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by
      change (MulAut.conjNormal (g*t)⁻¹) x = _
      rw [mul_inv_rev,map_mul]
      rfl)


omit [Finite G] in
lemma center_le : center G ≤ MulAction.stabilizer G χ := by
  intro g hg
  exact DFunLike.ext _ _ fun x => congrArg χ (Subtype.ext (by
    change g⁻¹ * x.val * g⁻¹⁻¹ = _
    rw [inv_inv,mul_assoc,mem_center_iff.mp hg,inv_mul_cancel_left]))

omit [Finite G] in
lemma translate (g : G) (x : A.V) (hx : x ∈ (A.restrict N).weight χ) :
    A.ρ g x ∈ (A.restrict N).weight (g • χ) := by
  intro t
  let u := MulAut.conjNormal g⁻¹ t
  have e : A.ρ u.val x = χ u • x := hx u
  change A.ρ t.val (A.ρ g x) = χ u • A.ρ g x
  rw [← map_smul, ← e]
  change (A.ρ t.val * A.ρ g) x = (A.ρ g * A.ρ (g⁻¹*t.val*g⁻¹⁻¹)) x
  rw [← map_mul, ← map_mul, inv_inv, ← mul_assoc g, mul_inv_cancel_left]


lemma dim_ge :
    (MulAction.stabilizer G χ).index * Module.finrank qbar ((A.restrict N).weight χ) ≤ A.dim := by
  let I := G ⧸ MulAction.stabilizer G χ
  let := Fintype.ofFinite I
  let W := (A.restrict N).weight χ
  let t (i : I) (f : I → W) := A.ρ i.out (f i).val
  let L : (I → W) →ₗ[qbar] A.V := {
    toFun f := ∑ i, t i f
    map_add' x y := (Finset.sum_congr rfl fun i _ => map_add (A.ρ i.out) _ _).trans
      Finset.sum_add_distrib
    map_smul' c x := (Finset.sum_congr rfl fun i _ => (A.ρ i.out).map_smul c _).trans
      (Finset.smul_sum ..).symm
  }
  have h : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun f hf => funext fun i => Subtype.ext ?_
    have e := (A.restrict N).weight_independent _
      (MulAction.injective_ofQuotientStabilizer G χ) (fun j => t j f) Finset.univ
      (fun j _ => by
        have he : j.out • χ = MulAction.ofQuotientStabilizer G χ j :=
          congrArg (MulAction.ofQuotientStabilizer G χ) j.out_eq
        rw [← he]
        exact translate A N χ j.out _ (f j).prop)
      hf i (Finset.mem_univ i)
    calc
      _ = (A.ρ i.out⁻¹ * A.ρ i.out) (f i).val := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
      _ = A.ρ i.out⁻¹ 0 := congrArg (A.ρ i.out⁻¹) e
      _ = _ := map_zero _

  rw [index_eq_card,Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    using! L.finrank_le_finrank_of_injective h

set_option backward.isDefEq.respectTransparency false in
theorem scalar (h : A.Irred) (hp : A.Primitive) (hχ : 0 < χ.toArtin.pair (A.restrict N))
    (g : N) : A.Acts g (χ g) := by
  let H := MulAction.stabilizer G χ
  let W : Subrepresentation (A.restrict H).ρ :=
    ⟨(A.restrict N).weight χ, fun t x hx => by
      have := translate A N χ t x hx
      rw [show t.val • χ = χ from t.prop] at this
      exact this⟩
  let B := (A.restrict H).subrep W
  have he : (B.pushSub).dim = H.index * Module.finrank qbar ((A.restrict N).weight χ) := by
    rw [pushSub, fromOpen, dim_coind _ _ _ H.subtype_injective, range_subtype]
    rfl
  have hm : A.mult ≤ B.pushSub.mult := by
    rw [mult_le_iff, ← h.pair_pos_iff, pair_comm, pushSub, pair_push_left]
    rw [pair_char] at hχ
    exact pair_pos_of_injective B (A.restrict H) hχ _ ((A.restrict H).incl_injective W)
  have ha : A.character = B.pushSub.character :=
    (iso_iff ..).mp (iso_of_mult_le _ _ hm (he.le.trans (dim_ge A N χ)))
  have hh := hp H (center_le N χ) B ha
  have hw : (A.restrict N).weight χ = ⊤ := by
    have e := (dim_eq_of_character_eq _ _ ha).trans he
    rw [index_eq_one.mpr hh,one_mul] at e
    exact Submodule.eq_top_of_finrank_eq e.symm
  exact LinearMap.ext fun x => (show x ∈ (A.restrict N).weight χ from hw.symm ▸ Submodule.mem_top) g

end Clifford

theorem Primitive.centrality (hp : A.Primitive) (h : A.Irred) (hk : Function.Injective A.ρ) :
    Brauer.Centrality G := by
  intro T ht hc
  obtain ⟨χ,hχ⟩ := (A.restrict T).exists_pair_char_pos h.dim_pos
  intro g hg
  have e := Clifford.scalar A T χ h hp hχ ⟨g,hg⟩
  exact mem_center_iff.mpr fun t => hk (by
    change A.ρ g = _ at e
    rw [map_mul,map_mul,e,mul_smul_comm,smul_mul_assoc,one_mul,mul_one])

end Artin

end OAI.NumberTheory.Transcendence
