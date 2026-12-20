module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Roll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

open Cabinet (Ink)
namespace Bale

variable {z} {u v w : Rod z.E} {α β : Ink}

open Rotor.Trine (window)
variable {f x y f' x' y' : z.Bale} {k l q : ℝˢ}

theorem D_quad (p b x y : z.Bale) :
    D p b + D x y ≤ D p y + D b x + D p x + D b y := by
  unfold D
  rw [dsq_symm b.face x.face,dsq_symm b.face y.face]
  exact dsq_quad ..

theorem D_tri (p x y : z.Bale) :
    D x y ≤ 2 * (D p x + D p y) := by
  have h := D_quad p p x y
  rw [show D p p = 0 from dsq_self _] at h
  trop -triggers

theorem D_nn (p x : z.Bale) : 0 ≤ D p x := sq_nonneg _

abbrev hoist (x : z.Bale) (v : Rod z.E) (α : Ink) :=
  x.move ((C).play hiSlot ((C).lamp v α))

/-- Ready for literal payment -/
def Load (x : z.Bale) (v : Rod z.E) (α : Ink) :=
  (R).Ready v (x.hoist v α).flag

theorem load (a : z.Pigment α) (e : x.Crackles v)
    (m : gS.Mod (x.hoist v α).cost) : x.Load v α :=
  ((x.hoist v α).ready v).mpr ⟨m,e.play (a.mark.works v)⟩

private theorem pay
    (m : (R).Mark α) (r : (R).Ready v x'.flag)
    (e : x'.flag = ((C).play hiSlot ((C).lamp v α)).move x.flag) :
    Paid x v 1 α x' := by
  refine ⟨m,x.box,x'.box,r,?_⟩
  change x'.flag.d₁ (((C).play hiSlot ((C).lamp v α)).move
    (((C).play hiSlot 1).move x.flag)) / _ ≺ₐ[_] _
  rw [Cabinet.play_one z.harp_live,e]
  simp; trop -triggers

private theorem passenger (r : x.Load v α) :
    Paid (x.hoist v α) v 1 0 (x.hoist v α) := by
  refine pay (R).mark_zero r ?_
  rw [Cabinet.lamp_zero,Cabinet.play_one z.harp_live]
  simp

/-- Net height claim against a loaded bale. -/
def net (v : Rod z.E) (p : z.Bale) (l : ℝˢ) (x : z.Bale) (α : Ink) :=
  (x.hoist v α).cost + l * D p x

def Bank (p : z.Bale) (v : Rod z.E) (l A : ℝˢ) :=
  ∀ b : z.Bale, ∀ t : Pick z.E, Blue t →
    A ≤ₐ[g] b.joule v t + l*(D p b)/2

/-- Two-atom roll, gauged by a banked joule lower bound. -/
theorem bank {p : z.Bale} {A : ℝˢ}
    (m : Bid l) (floor : Bank p v l A) (a : z.Pigment α)
    (r : x.Load v α) (s : y.Load v (-α)) :
    A ≤ₐ[g] (net v p l x α + net v p l y (-α))/2 := by
  obtain ⟨b,t,T,h,_⟩ := roll (k:=0) (x:=x) (y:=y) (by trop) m
    (rich_base a) (C).works_one (passenger r)
    (pay a.mark (x':=x.hoist v α) r rfl)
    (pay a.neg.mark (x':=y.hoist v (-α)) s rfl)
  unfold window at h
  unfold net
  xtrop -triggers only [m,floor b t T,h,
    (b.move ((C).play hiSlot 1)).cost_nn,D_quad p b x y,l*l]
end Bale

end Archive
end OAI.NumberTheory.RankCircuits
