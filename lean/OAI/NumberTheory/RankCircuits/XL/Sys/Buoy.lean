module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sea
public import OAI.NumberTheory.RankCircuits.XL.Sys.Spray
public import OAI.NumberTheory.RankCircuits.XL.Sys.Portrait
public import OAI.NumberTheory.RankCircuits.XL.Sys.Pulse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open scoped Matrix
namespace Bay

variable {p : Primes} (b : Bay p)

def current : GQ →* End ℤ_[p] b.H :=
  DistribMulAction.toModuleEnd _ _

@[simp] lemma current_apply (g : GQ) (x : b.H) : b.current g x = g • x := rfl

abbrev tr : GQ → End ℤ_[p] b.H := pulse b.current (chi p)

lemma tr_apply (g : GQ) (x : b.H) :
    b.tr g x = g • x + chi p g • g⁻¹ • x := rfl

lemma tr_ga (g : GQ) (a : GA) (x : b.H) :
    b.tr g (a • x) = a • b.tr g x := by
  rw [tr_apply, tr_apply, smul_add, smul_comm g a, smul_comm g⁻¹ a, smul_comm a (chi p g)]

abbrev sea := Tide p b.H

def lap (g : GQ) : End (QL p) b.sea :=
  Wave.act _ (b.tr g)

@[simp] lemma lap_sample (g : GQ) (x : b.sea) (z) :
    b.lap g x z = b.tr g (x z) := rfl

lemma lap_apply (g : GQ) (x : b.sea) :
    b.lap g x = g • x + chi p g • g⁻¹ • x := rfl

lemma lap_apply' (g : GQ) (x : b.sea) :
    b.lap g x = g • x + qi p g • g⁻¹ • x := by
  rw [lap_apply]
  exact congrArg _ (Wave.ink_smul _ _).symm

lemma lap_ga (g : GQ) (a : GA) (x : b.sea) :
    b.lap g (a • x) = a • b.lap g x :=
  Wave.ext fun _ => b.tr_ga _ _ _

lemma centered (x : b.sea) : Centered x :=
  Wave.centered.mpr fun _ => SymH.centered _

/-- Joint eigenspace, not indexed by packets yet. -/
def glows (a : GQ → QL p) : Submodule (QL p) b.sea where
  carrier := {x | ∀ g, b.lap g x = a g • x}
  zero_mem' := fun _ => by rw [map_zero, smul_zero]
  add_mem' h k _ := by rw [map_add, smul_add, h, k]
  smul_mem' _ _ h _ := by rw [map_smul, h, smul_comm]

abbrev deck (V : b.packets) := b.glows V.tr

def Eigen (V : b.packets) (x : b.sea) : Prop := ∀ g : GQ, b.lap g x = V.tr g • x

abbrev pier (L : Level) := fixedSpace ℤ_[p] b.H L

/-- A packet occurs over S. -/
def Occurs (S : Submodule ℤ_[p] b.H) (V : b.packets) : Prop :=
  ∃ x ∈ Wave.over (QL p) S, x ≠ 0 ∧ b.Eigen V x

abbrev Hears (L : Level) := b.Occurs (b.pier L)

/-- A trace-stable module at finite level. -/
structure Post (S : Submodule ℤ_[p] b.H) : Prop where
  level : ∃ L : Level, L.Good ∧ S ≤ b.pier L
  closed (g) : ∀ x ∈ S, b.tr g x ∈ S

lemma post_pier {L : Level} (g : L.Good) : b.Post (b.pier L) :=
  ⟨⟨_,g,le_rfl⟩, fun k _ h => Fixed.map h _ (b.tr_ga k)⟩

lemma post_of_gq {S : Submodule ℤ_[p] b.H} {L : Level} (g : L.Good) (l : S ≤ b.pier L)
    (m : ∀ u : GQ, ∀ x ∈ S, u • x ∈ S) : b.Post S :=
  ⟨⟨_,g,l⟩, fun _ _ h => S.add_mem (m _ _ h) (S.smul_mem _ (m _ _ h))⟩

variable {b} {V : b.packets} {S S' : Submodule ℤ_[p] b.H} {L : Level} {x y : b.sea}

@[simp] lemma mem_deck : x ∈ b.deck V ↔ b.Eigen V x := Iff.rfl

lemma pier_over : x ∈ Wave.over (QL p) (b.pier L) ↔ Fixed L x := Wave.fixed.symm

lemma hears_iff : b.Hears L V ↔ ∃ x, Fixed L x ∧ x ≠ 0 ∧ b.Eigen V x := by
  simp only [Hears, Occurs, pier_over]

lemma Occurs.mono (h : b.Occurs S V) (l : S ≤ S') : b.Occurs S' V :=
  have ⟨x,hx,hn,he⟩ := h
  ⟨x, Wave.over_mono l hx, hn, he⟩

lemma Eigen.zero : b.Eigen V 0 := (b.deck V).zero_mem

lemma Eigen.add (hx : b.Eigen V x) (hy : b.Eigen V y) : b.Eigen V (x+y) :=
  (b.deck V).add_mem hx hy

lemma Eigen.sub (hx : b.Eigen V x) (hy : b.Eigen V y) : b.Eigen V (x-y) :=
  (b.deck V).sub_mem hx hy

lemma Eigen.smul (hx : b.Eigen V x) (a : QL p) : b.Eigen V (a • x) :=
  (b.deck V).smul_mem _ hx

lemma Eigen.ga (hx : b.Eigen V x) (a : GA) : b.Eigen V (a • x) :=
  fun _ => by rw [lap_ga, hx, smul_comm]

/-- Any nonzero stable eigenspace contains a copy of the packet. -/
lemma copy (S : Submodule (QL p) b.sea)
    (m : ∀ g : GQ, ∀ x ∈ S, g • x ∈ S)
    (e : ∀ x ∈ S, b.Eigen V x) (n : S ≠ ⊥) :
    ∃ f : (Fin 2 → QL p) →ₗ[QL p] b.sea, (∀ v, f v ∈ S) ∧ Function.Injective f ∧
      ∀ g v, g • f v = f (V.rho g *ᵥ v) := by
  obtain ⟨f,mem,-,inj,act⟩ := Mirror.replicate b.anchor (DistribMulAction.toModuleEnd _ _)
    V S m (fun g x hx => (b.lap_apply' g x).symm.trans (e x hx g))
    ⊥ (fun g x hx => by rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _)
    (mt le_bot_iff.mp n)
  exact ⟨f,mem,inj,act⟩
