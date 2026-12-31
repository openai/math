module

public import OAI.CategoryTheory.Langlands.Shoes
public import OAI.NumberTheory.Langlands.Wires.Size
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Simulating through matrices

Extend a rank-scaling relation by clearing denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Wires
open scoped Ac

universe u v
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]

/-- A partial simulation, scaling all window ranks with a fixed multiplier.
Its domain should be large enough to clear denominators on the left. -/
public structure Sim (W : Wires N C) (V : Wires M D) (F : N → M) (r : ℝ) where
  Val {X Y : N} (f : W.Mat X Y) (g : V.Mat (F X) (F Y)) : Prop
  one (X : N) : Val (aid (W.wire X)) (aid _)
  seq {X Y Z : N} {f : W.Mat X Y} {g : W.Mat Y Z} {f' g'} :
    Val f f' → Val g g' → Val (f ≫ₐ g) (f' ≫ₐ g')
  add {X Y : N} {f g : W.Mat X Y} {f' g'} : Val f f' → Val g g' → Val (f + g) (f' + g')
  neg {X Y : N} {f : W.Mat X Y} {f'} : Val f f' → Val (-f) (-f')
  scale {X Y : N} {f : W.Mat X Y} {f'} (h : Val f f') (d : ℝ) :
    V.crk d f' = W.crk d f * r
  clears {X Y : N} (f : W.Mat X Y) :
    ∃ (a : W.Mat X X), ∃ a' b', a.IsIso ∧ Val a a' ∧ Val (a ≫ₐ f) b'

namespace Sim

open CategoryTheory.Langlands

variable {W : Wires N C} {V : Wires M D} {F : N → M} {r : ℝ}
    (R : W.Sim V F r) {X Y : N}

lemma zero {g : V.Mat (F X) (F Y)} (h : R.Val 0 g) : g = 0 := by
  apply V.coeff_ext
  intro d
  rw [coeff_zero]
  apply (len_faithful D).rk_eq_zero.mp
  rw [← crk, R.scale h, crk, coeff_zero, Length.rk_zero, zero_mul]

lemma uniq {f : W.Mat X Y} {g g'} (h : R.Val f g) (h' : R.Val f g') : g = g' := by
  rw [← sub_eq_zero, sub_eq_add_neg]
  apply R.zero
  rw [← add_neg_cancel f]
  exact R.add h (R.neg h')

lemma inv {a : W.Mat X X} {b} (ha : a.IsIso) (h : R.Val a b) :
    b.IsIso := by
  apply V.isIso_of_coeff _ zero_lt_one
  have rk : (len D).rk (V.coeff b 1) = len D (V.eval 1 (F X)) := by
    have eq : W.crk 1 a = W.crk 1 (aid (W.wire X)) := by
      rw [crk, (len C).rk_epic (W.coeff_isIso ha 1).epic, crk, coeff_aid, Length.rk_aid]
    rw [← crk, R.scale h, eq, ← R.scale (R.one X), crk, coeff_aid, Length.rk_aid]
  exact (len_faithful D).isIso_iff.mpr ⟨rk,rk⟩

def ground : Shoes.Ground (fun X => W.wire X) (fun X => V.wire (F X)) where
  Val := R.Val
  one := R.one
  seq := R.seq
  add := R.add
  uniq := R.uniq
  clears f := by
    obtain ⟨a,a',b',ha,h,k⟩ := R.clears f
    exact ⟨a,a',b',h,ha,R.inv ha h,k⟩

/-- Totalized simulation. -/
public def shoes : Shoes (fun X => W.wire X) (fun X => V.wire (F X)) :=
  R.ground.shoes

public theorem sent {f : W.Mat X Y} {g} (h : R.Val f g) :
    R.shoes.send f = g :=
  R.ground.extend h

public theorem crk_send (f : W.Mat X Y) (d : ℝ) :
    V.crk d (R.shoes.send f) = W.crk d f * r := by
  obtain ⟨a,a',b',ha,h,k⟩ := R.clears f
  have hb : a'.IsIso := R.inv ha h
  have e := R.scale k d
  rw [← R.sent k, Shoes.send_seq, R.sent h, crk, crk, coeff_seq, coeff_seq,
    (len D).rk_epic_seq (V.coeff_isIso hb d).epic,
    (len C).rk_epic_seq (W.coeff_isIso ha d).epic] at e
  exact e

end Sim
end OAI.NumberTheory.Langlands.Wires
