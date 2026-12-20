module

public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH
public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw

/-!
# Transport of commuting actions

We define total operations (by choice, fallback to zero bridge/trivial action).
This is useful for keeping downstream definitions independent of proofs
that loop laws hold, the diagnostic holds, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

variable (p : Primes) (t : Primes → ℤ_[p])
  {V : Type*} [AddCommGroup V] [DistribMulAction QG V]
  [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
  (loop : V → (QG → Divs p) → Prop)

namespace SymH

/-- Properties of a bridge into sections. -/
structure IsBridge (f : SymH p t →ₗ[ℤ_[p]] Sect V) : Prop where
  shift : ∀ (g : GA) x, f (g • x) = g • f x
  injective : Function.Injective f
  image : ∀ s, (∃ x, f x = s) ↔ Centered s ∧ Localized p t s
  loops : ∀ x g, loop (f x g) (fun γ => x.val g ∞ (γ • ∞))

open scoped Classical in
/-- Total choice of bridge. -/
def bridge : SymH p t →ₗ[ℤ_[p]] Sect V :=
  if h : ∃ f, IsBridge p t loop f then h.choose else 0

lemma bridge_shift (g : GA) (x : SymH p t) :
    bridge p t loop (g • x) = g • bridge p t loop x := by
  unfold bridge
  split
  · next h => exact h.choose_spec.shift g x
  · simp


lemma isBridge_bridge (h : ∃ f, IsBridge p t loop f) :
    IsBridge p t loop (bridge p t loop) := by
  rw [bridge, dite_eq_left h]
  exact h.choose_spec

variable (B : Type*) [Monoid B] [DistribMulAction B (Sect V)]

structure Compatible (ρ : B →* Module.End ℤ_[p] (SymH p t)) : Prop where
  shift : ∀ b (g : GA) x, ρ b (g • x) = g • ρ b x
  intertwine : ∀ b x, bridge p t loop (ρ b x) = b • bridge p t loop x

open scoped Classical in
/-- Transport B-action back. -/
def transport : B →* Module.End ℤ_[p] (SymH p t) :=
  if h : ∃ ρ, Compatible p t loop B ρ then h.choose else 1

lemma transport_shift (b : B) (g : GA) (x : SymH p t) :
    transport p t loop B b (g • x) = g • transport p t loop B b x := by
  unfold transport
  split
  · next h => exact h.choose_spec.shift ..
  · rfl

variable {p t loop}
variable [SMulCommClass B GA (Sect V)] [SMulCommClass B ℤ_[p] (Sect V)]

lemma exists_compatible (h : IsBridge p t loop (bridge p t loop)) :
    ∃ ρ, Compatible p t loop B ρ := by
  have e (b : B) (x : SymH p t) : ∃ y, bridge p t loop y = b • bridge p t loop x := by
    let f := DistribSMul.toLinearMap ℤ_[p] (Sect V) b
    have hf (g : GA) z : f (g • z) = g • f z := smul_comm b g z
    obtain ⟨c,l⟩ := (h.image _).mp ⟨x,rfl⟩
    exact (h.image _).mpr ⟨c.map f hf,l.map f hf⟩
  choose a ha using e
  let r (b : B) : Module.End ℤ_[p] (SymH p t) := {
    toFun := a b
    map_add' := fun _ _ => h.injective (by simp [ha])
    map_smul' := fun c x => h.injective (by simp [ha, smul_comm b c])
  }
  let m : B →* Module.End ℤ_[p] (SymH p t) := {
    toFun := r
    map_one' := LinearMap.ext fun x => h.injective (by simp [r,ha])
    map_mul' := fun _ _ => LinearMap.ext fun x => h.injective (by simp [r,ha,mul_smul])
  }
  exact ⟨m,
    fun b g x => h.injective (by simp [m,r,ha,h.shift,smul_comm b g]),
    ha⟩

variable {B}

lemma bridge_transport (h : IsBridge p t loop (bridge p t loop)) (b : B) (x : SymH p t) :
    bridge p t loop (transport p t loop B b x) = b • bridge p t loop x := by
  rw [transport, dite_eq_left (exists_compatible B h)]
  exact (exists_compatible B h).choose_spec.intertwine ..

end SymH

end OAI.NumberTheory.RankCircuits.XL.Auto
