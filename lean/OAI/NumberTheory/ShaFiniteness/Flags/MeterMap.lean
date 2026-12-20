module

public import OAI.NumberTheory.ShaFiniteness.Flags.Meter
public import OAI.NumberTheory.ShaFiniteness.Flags.Restrict

/-!
# Meter embeddings and restriction

A gate-equivariant embedding of rank lattices (up to constant scale factor)
transfers meters and their tensor property by flag push.

A gate-stable complete sublattice inherits a gate action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X Y : Type*} [Flags X] [Flags Y]
variable {c : ℝ} {f : Obj X → Obj Y}

lemma Push.push_gateAct (hf : Push c f)
    {ρ : GateAction (Obj X)} {σ : GateAction (Obj Y)} {g k : Gate}
    (h : ∀ U, f (ρ g U) = σ k (f U)) (x : X) :
    push f (gateAct ρ g x) = gateAct σ k (push f x : Y) := by
  refine cut_ext fun t => ?_
  rw [gateAct, gateAct, hf.cut_push, (ρ g).toPush.cut_push, (σ k).toPush.cut_push,
    hf.cut_push, h]

namespace Meter

variable (m : Meter X) (ρ : GateAction (Obj Y)) (hf : Embed c f)
variable (h : ∀ g U, f (m.action g U) = ρ g (f U))

/-- Transfer a meter along an equivariant embedding (up to scaling). -/
def map (hf : Embed c f) (h : ∀ g U, f (m.action g U) = ρ g (f U)) : Meter Y where
  action := ρ
  dial a := push f (m.dial a)
  dial_zero := by rw [m.dial_zero, hf.toPush.push_zero]
  dial_dist_sq a b := by rw [hf.dist_push_sq, m.dial_dist_sq, hf.toGrade.rate_eq, mul_assoc]
  dial_law a := by
    rw [hf.toGrade.marginal_push, m.dial_law, hf.toGrade.rate_eq,
      ENNReal.ofReal_mul hf.nonneg, mul_smul]
  pos _ _ g hp := by rw [← hf.toPush.push_gateAct (h g), m.pos _ _ _ hp]
  neg _ _ g hn := by rw [← hf.toPush.push_gateAct (h g), m.neg _ _ _ hn]

lemma action_map : (m.map ρ hf h).action = ρ := rfl

lemma dial_map (a) : (m.map ρ hf h).dial a = push f (m.dial a) := rfl

lemma eval_map (z) : (m.map ρ hf h).eval z = push f (m.eval z) :=
  (hf.toPush.push_gateAct (h z.gate) (m.dial z.vec)).symm

lemma read_map {α : Type*} (r : TapeBits → α) :
    (m.map ρ hf h).read r = push f (m.read r) :=
  m.eval_map ..

lemma tensor_map (ht : m.Tensor) : (m.map ρ hf h).Tensor := by
  intro I J hd x x' y y' hx hx' hy hy'
  rw [eval_map, eval_map, eval_map, eval_map, ← hf.push_cadd, ← hf.push_cadd,
    hf.dist_push_sq, hf.dist_push_sq, hf.dist_push_sq, ht hd hx hx' hy hy', mul_add]

end Meter

namespace GateAction

variable {L : Type*} [RankLat L]

lemma mem_iff_of_stable {ρ : GateAction L} {S : CompleteSublattice L}
    (h : ∀ g ⦃U⦄, U ∈ S → ρ g U ∈ S) (g U) : U ∈ S ↔ ρ g U ∈ S := by
  refine ⟨fun hu => h g hu, fun hu => ?_⟩
  simpa only [map_inv, RIso.inv_apply_apply] using h g⁻¹ hu

/-- Restrict a gate action to a stable sublattice. -/
def restrict (ρ : GateAction L) (S : CompleteSublattice L)
    (h : ∀ g ⦃U⦄, U ∈ S → ρ g U ∈ S) : GateAction S where
  toFun g := (ρ g).restrict S S (mem_iff_of_stable h g)
  map_one' := RIso.ext fun U => Subtype.ext (show ρ 1 U = _ from by rw [map_one]; rfl)
  map_mul' g k := RIso.ext fun U => Subtype.ext (show ρ (g * k) U = _ from by rw [map_mul]; rfl)

lemma coe_restrict (ρ : GateAction L) (S : CompleteSublattice L)
    (h) (g) (U : S) : ↑(ρ.restrict S h g U) = ρ g U :=
  rfl

end GateAction

end OAI.NumberTheory.ShaFiniteness
