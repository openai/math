module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Dust
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

local notation "B" => M →ₗ[F p] F p

variable (D : Dust p M)

variable {K : Type} [AddCommGroup K] [Module (F p) K]
variable {actn : G p → K → K} {P Q : (D.L.H → F p) → Prop}

def Scales (actn : G p → K → K) (v : B →ₗ[F p] K) : Prop :=
  ∀ g b, v (D.wind g b) = actn g (v b)

lemma mark (π : D.L.Pin P Q actn) {x} (hx : D.Layer P x) :
    ∃ v : Subtype (D.Scales actn), ∀ b, π.mark (D.ray x b) (v.val b) := by
  choose f hf using fun b => π.has (hx.2 b)
  have add (a b) : f (a+b) = f a + f b := by
    rw [← sub_eq_iff_eq_add]
    have hp := π.sub (hf (a+b)) (hf b)
    have he : D.ray x (a+b) - D.ray x b = D.ray x a := by
      ext; exact add_sub_cancel_right ..
    rw [he] at hp
    exact π.unique hp (hf a)
  refine ⟨⟨(AddMonoidHom.mk' f add).toZModLinearMap p, fun g b => ?_⟩, hf⟩
  exact π.unique (hf _) (π.shift (hf b) (D.carried hx.1 g b))

lemma pay (π : D.L.Pin P Q actn) {m n}
    (hm : Thin p m (Subtype (D.Scales actn)))
    (hn : Thin p n (Subtype (D.Layer Q))) :
    Thin p (m+n) (Subtype (D.Layer P)) := by
  choose f hf using fun x : Subtype (D.Layer P) => D.mark π x.property
  apply thin_step hm hn f
  intro x y he
  refine ⟨x.property.1.sub y.property.1, fun b => ?_⟩
  have hp := π.sub (hf x b) (hf y b)
  rw [he,sub_self] at hp
  have eq : D.ray (x.val - y.val) b = D.ray x.val b - D.ray y.val b :=
    funext fun _ => map_sub b _ _
  rw [eq]
  exact π.pass hp

variable [Finite M]

lemma scales_top (z : M)
    (hz : D.Scales (fun _ a => a) (evalEquiv (F p) M z)) : D.Top z := by
  intro g
  apply (evalEquiv (F p) M).injective
  apply LinearMap.ext
  intro b
  change b (D.act g z) = b _
  rw [map_smul,smul_eq_mul]
  have e : (b.comp (D.act g)) z = D.wind g (b.comp (D.act g)) z := (hz g (b.comp (D.act g))).symm
  rwa [wind_val, LinearMap.comp_apply,LinearMap.comp_apply, ← Module.End.mul_apply,
      ← map_mul, mul_inv_cancel,map_one, Module.End.one_apply] at e

lemma pay_entry {m n} (hm : Thin p m (Subtype D.Top))
    (hn : Thin p n (Subtype (D.Layer (D.L.Depth 1)))) :
    Thin p (m+n) (Subtype D.Fleck) := by
  refine thin_sub (D.pay D.L.entry ?_ hn) (fun _ => D.layer_start)
  let e := evalEquiv (F p) M
  have hs (v : Subtype (D.Scales (fun _ (a : F p) => a))) : D.Top (e.symm v.val) := by
    apply D.scales_top
    rw [e.apply_symm_apply]
    exact v.property
  refine hm.inj (fun v => ⟨_,hs v⟩) ?_
  intro x y eq
  exact Subtype.ext (e.symm.injective (congrArg (fun z : Subtype D.Top => z.val) eq))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
