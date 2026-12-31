module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Peeling at a unary station
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

section

variable {s : PIT.Station I} {x : Qty} {a : Batch M.N}

lemma start_shoal (h : Shoal s x a) (f) : Shoal {s with starts := f} x a where
  width := by
    obtain ⟨y,⟨g,h,j,k⟩,r⟩ := h.width
    exact ⟨y,⟨g,h,j,k⟩,r⟩
  allowed := h.allowed
  spare := h.spare

lemma start_swarm (h : Swarm s x a) (f) : Swarm {s with starts := f} x a :=
  ⟨start_shoal h.toShoal f,h.white,h.markers⟩

lemma start_cal {vol} {lamp : Lamps M} (g : Calories s lamp vol) (f) :
    Calories {s with starts := f} lamp vol :=
  ⟨g.pad,g.scale,g.pos,fun h => g.iff (start_shoal h s.starts)⟩

end

private lemma onSlots (p : P.Good) (a : Bool) :
    P.F.onSlots {P.s.slot a} = P.side a := by
  let t : Stereo.Twin := ⟨P.s.x,P.s.y,P.X,P.Y⟩
  have h : t.Good := ⟨p.sane.diff,p.left,p.right⟩
  cases a
  · exact h.fx
  · exact h.fy

private lemma eq (p : P.Good) (r : Cab M P) (a : Bool) :
    (r.station P.F).onSlots {P.s.slot a} =
      { r.station (P.side a) with starts := (r.station P.F).starts } := by
  rw [← onSlots p]
  rfl

namespace Essentials
variable [Serre.Available.{0}] {c : Census} (k : Essentials r c)
include k

lemma peeler (a) :
    Peeler (r.station P.F) r.bare.lamp {P.s.slot a} {P.s.slot (!a)} where
  solo := k.solo
  sep := by
    rw [Finset.disjoint_singleton_left,Finset.mem_singleton]
    cases a
    · exact k.good.sane.diff
    · exact k.good.sane.diff.symm
  cover := by
    change P.F.slots ⊆ _
    rw [k.good.slots]
    cases a
    · rw [Finset.singleton_union]; exact Finset.Subset.refl _
    · rw [Finset.union_comm, Finset.singleton_union]; exact Finset.Subset.refl _
  cal := by
    rw [eq k.good]
    obtain ⟨_,cal,_⟩ := k.unary a
    exact ⟨_,start_cal cal _⟩

lemma peel {x A} (h : Swarm (r.station P.F) x A) (a : Bool) :
    let S : Finset ℕ := {P.s.slot a}
    Swarm (r.station (P.side a)) (x.onSlots S) (M.blur S A) ∧
      (mealMap r.U r.bare.lamp (M.unblur S A)).IsIso := by
  obtain ⟨_,cal⟩ := k.calories
  refine ⟨?_,(k.peeler a).mealIso (cal.tandem h ..)⟩
  have w := (k.peeler a).swarm (cal.tandem h ..)
  rw [eq k.good] at w
  exact start_swarm w (r.station (P.side a)).starts
