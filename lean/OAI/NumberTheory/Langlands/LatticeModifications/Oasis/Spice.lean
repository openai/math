module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flavor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current

/-!
# Transport for peeled portions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Cuisine Tide PIT Supply
open scoped Ac

variable [Serre.Available.{0}]
  {I : Type} {M : Machine I} {s : PIT.Station I}
  {p : Lamps M} {S T : Finset ℕ}
  {hi : Qty → Prop}

structure Spice (s : PIT.Station I) (r : Portion s.U p) (hi : Qty → Prop) : Prop where
  flavor {q} : s.F.White q → hi q → ∃ c, Flavor s r q c
  sends {q q' a b} : hi q → hi q' → q ≤ q' → Swarm s q a → Swarm s q' b →
    ∀ f : Tape M a b, (mealMap s.U p f).push (r q a) ≤ r q' b

structure Tectonic (s : PIT.Station I) (S T : Finset ℕ)
    (r : Portion s.U p) (hi : Qty → Prop) : Prop where
  sends {q q' a b} : hi q → hi q' → q ≤ q' →
    Tandem s p S T q a → Tandem s p S T q' b →
    ∀ f : Tape M a b, (mealMap s.U p f).push (r q a) ≤ r q' b
  reaches {q a b} : hi q → Tandem s p S T q a → Tandem s p S T q b →
    ∀ f : Tape M a b, (mealMap s.U p f).IsIso → (mealMap s.U p f).push (r q a) = r q b

variable {q : Qty} {a b : Batch M.N}
variable {r : Portion s.U p}
namespace Tectonic

variable (h : Tectonic s S T r hi)
include h

lemma symm : Tectonic s T S r hi where
  sends x y e a b := h.sends x y e a.symm b.symm
  reaches x a b := h.reaches x a.symm b.symm

lemma join {v : Portion s.U p} (k : Tectonic s S T v hi) :
    Tectonic s S T (fun q a => r q a ⊔ v q a) hi where
  sends x y e a b f := by
    rw [Mor.push_sup]
    exact sup_le_sup (h.sends x y e a b f) (k.sends x y e a b f)
  reaches x a b f i := by
    rw [Mor.push_sup, h.reaches x a b f i, k.reaches x a b f i]

lemma carry {i} (x : hi q) (path : Current s p False (Tandem s p S T q) a b i) :
    i.hom.push (r q a) = r q b := by
  refine path.push _ ?_
  rintro _ _ a b i ⟨f,e,_⟩
  rw [← e]
  exact h.reaches x a b f (e.symm ▸ i.hom_isIso)

end Tectonic

lemma Spice.peel {axis : Qty → Prop} (h : Spice (s.onSlots S) r axis)
    (k : Peeler s p S T) (localize : ∀ q, hi q → axis (q.onSlots S)) :
    Tectonic s S T (r.peel S) hi where
  sends x y e a b := k.peelSends a b
    (h.sends (localize _ x) (localize _ y)
      (fun _ => by simp only [Qty.onSlots]; split; exact e _; rfl)
      (k.swarm a) (k.swarm b))
  reaches x a b := k.peelIso a b
    ((h.flavor (k.swarm a).white (localize _ x)).choose_spec.iso (k.swarm a) (k.swarm b))

/-! Swarm, spice and calories are independent of a station's start function. -/

section

omit [Serre.Available]

variable (starts : I → Tokens → Prop)

lemma change_shoal (ha : Shoal s q a) : Shoal {s with starts} q a where
  width := by
    obtain ⟨_,n,t⟩ := ha.width
    exact ⟨_,⟨n.supports,n.current,n.le,n.upper⟩,t⟩
  allowed := ha.allowed
  spare := ha.spare

lemma change_swarm (ha : Swarm s q a) : Swarm {s with starts} q a :=
  ⟨change_shoal _ ha.toShoal,ha.white,ha.markers⟩

lemma restore_swarm {starts : I → Tokens → Prop}
    (ha : Swarm {s with starts} q a) : Swarm s q a :=
  change_swarm (s := {s with starts}) s.starts ha

lemma change_calories {v} (h : Calories s p v) : Calories {s with starts} p v where
  pad := h.pad
  scale := h.scale
  pos := h.pos
  iff ha := h.iff (change_shoal (s := {s with starts}) s.starts ha)

end

section
variable (starts : I → Tokens → Prop)
lemma Spice.change (h : Spice s r hi) : Spice {s with starts} r hi where
  flavor w x := by
    obtain ⟨c,z⟩ := h.flavor w x
    exact ⟨c, fun a => z.length (restore_swarm a),
      fun a b => z.sends (restore_swarm a) (restore_swarm b)⟩
  sends x y e a b := h.sends x y e (restore_swarm a) (restore_swarm b)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
