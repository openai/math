module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Pins
public import OAI.NumberTheory.RankCircuits.XL.Pit.Slim

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module

/-- A tame module, presented with a tame level through which inertia acts.
Continuity on the rest not needed here. -/
structure Dust (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module (F p) M] where
  act : G p →* Module.End (F p) M
  L : Loop p
  level (g : L.H) : act g.val = 1

namespace Dust
variable {M : Type} [AddCommGroup M] [Module (F p) M]
variable (D : Dust p M)

structure Fleck (x : G p → M) : Prop where
  locally : IsLocallyConstant x
  law (g h) : x (g*h) = x g + D.act g (x h)

def Top (v : M) : Prop := ∀ g, D.act g v = ω p g • v

lemma find [Finite M] (ρ : G p →* Module.End (F p) M)
    (hc : ∀ v, IsLocallyConstant fun g => ρ g v)
    (hw : ∀ g ∈ wild p, ρ g = 1) :
    ∃ D : Dust p M, D.act = ρ := by
  let S := ⋂ v, {g | ρ g v = v}
  obtain ⟨L,hL⟩ := Loop.refine S (isOpen_iInter_of_finite fun v => hc v {v}) (by
    intro g hg
    exact Set.mem_iInter.mpr fun v => show ρ g v = v from by rw [hw _ hg]; rfl)
  exact ⟨⟨ρ,L,fun g => LinearMap.ext (fun v => Set.mem_iInter.mp (hL g.property) v)⟩,rfl⟩

variable {x y : G p → M}

lemma Fleck.sub {D : Dust p M} (hx : D.Fleck x) (hy : D.Fleck y) :
    D.Fleck (x-y) where
  locally := hx.locally.sub hy.locally
  law g h := by rw [Pi.sub_apply,hx.law,hy.law,Pi.sub_apply,Pi.sub_apply,map_sub]; abel

def wind (g : G p) : Module.End (F p) (M →ₗ[F p] F p) where
  toFun b := ω p g • b.comp (D.act g⁻¹)
  map_add' b c := by rw [LinearMap.add_comp, smul_add]
  map_smul' a b := by rw [LinearMap.smul_comp, smul_comm, RingHom.id_apply]

lemma wind_val (g) (b) (v) : D.wind g b v = ω p g * b (D.act g⁻¹ v) := rfl

lemma wind_mul (g h b) : D.wind (g*h) b = D.wind g (D.wind h b) := by
  refine LinearMap.ext (fun v => ?_)
  rw [wind_val,wind_val,wind_val,map_mul,mul_inv_rev,map_mul,
    Module.End.mul_apply,mul_assoc]

lemma wind_one (b) : D.wind 1 b = b := by
  refine LinearMap.ext (fun v => ?_)
  rw [wind_val,map_one,one_mul,inv_one,map_one,Module.End.one_apply]

lemma wind_surj (g) : Surjective (D.wind g) :=
  fun b => ⟨D.wind g⁻¹ b, by rw [← wind_mul,mul_inv_cancel,wind_one]⟩

def ray (x : G p → M) (b : M →ₗ[F p] F p) (g : D.L.H) : F p := b (x g)

lemma carried (hx : D.Fleck x) (g b) :
    D.L.Carried g (D.ray x b) (D.ray x (D.wind g b)) := by
  intro j h he
  have e := congrArg x he
  rw [hx.law,hx.law,D.level,Module.End.one_apply,add_comm,add_right_inj] at e
  rw [ray,wind_val,e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,map_one]
  rfl

def Layer (P : (D.L.H → F p) → Prop) (x : G p → M) : Prop :=
  D.Fleck x ∧ ∀ b, P (D.ray x b)

lemma layer_start (hx : D.Fleck x) : D.Layer D.L.Start x := by
  refine ⟨hx, fun b => finds_glow
    ((hx.locally.comp b).continuous.comp continuous_subtype_val) (fun g h => ?_)⟩
  rw [ray, Subgroup.coe_mul,hx.law,D.level,Module.End.one_apply,map_add,
    D.L.ω_eq g.property,one_mul]
  rfl

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
