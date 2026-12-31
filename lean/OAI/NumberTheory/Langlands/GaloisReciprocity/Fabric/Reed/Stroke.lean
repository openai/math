module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Nib
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Axis

/-!
# Horizontal strokes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] {X : B.R.N}

open OrderDual

variable (c : Backdrop T) (j : Bool)

/-- Width-`w` horizontal product predicate and same predicate in the seat. -/
def Stroke (w : NNReal) (x : (duo T).pred (A.tapeWire w ⊗ₒ X))
    (u : (c.seat A).Ecut (B.R.ofN X) w) : Prop :=
  ∃ d : Vial A w X, x = T.axis j d ∧ u = nib c A d

variable {c j} {w : NNReal} {x y : (duo T).pred (A.tapeWire w ⊗ₒ X)}
  {u v : (c.seat A).Ecut (B.R.ofN X) w}

namespace Stroke

theorem sup (h : Stroke c j w x u) (k : Stroke c j w y v) : Stroke c j w (x ⊔ y) (u ⊓ v) := by
  rcases h with ⟨d,rfl,rfl⟩
  rcases k with ⟨e,rfl,rfl⟩
  exact ⟨d ⊔ e, ((T.axis j).app_sup ..).symm, rfl⟩

theorem inf (h : Stroke c j w x u) (k : Stroke c j w y v) : Stroke c j w (x ⊓ y) (u ⊔ v) := by
  rcases h with ⟨d,rfl,rfl⟩
  rcases k with ⟨e,rfl,rfl⟩
  exact ⟨d ⊓ e, ((T.axis j).app_inf ..).symm, rfl⟩

theorem le (h : Stroke c j w x u) (k : Stroke c j w y v) : u ≤ v ↔ y ≤ x := by
  rcases h with ⟨d,rfl,rfl⟩
  rcases k with ⟨e,rfl,rfl⟩
  exact (T.axis j).app_le_app.symm

theorem eq (h : Stroke c j w x u) (k : Stroke c j w y v) : u = v ↔ x = y := by
  rw [le_antisymm_iff,h.le k,k.le h,and_comm, ← le_antisymm_iff]

theorem unique (h : Stroke c j w x u) (k : Stroke c j w x v) : u = v := (h.eq k).mpr rfl

theorem top (c : Backdrop T) (j : Bool) (w : NNReal) :
    Stroke (A := A) (X := X) c j w ⊤ ⊥ :=
  ⟨⊤,(T.axis j).app_top.symm,rfl⟩

theorem bot (c : Backdrop T) (j : Bool) (w : NNReal) :
    Stroke (A := A) (X := X) c j w ⊥ ⊤ :=
  ⟨⊥,(T.axis j).app_bot.symm,rfl⟩

theorem gap_eq (h : Stroke c j w x u) (k : Stroke c j w y v) :
    gap u v = gap y x := by
  rcases h with ⟨d,rfl,rfl⟩
  rcases k with ⟨e,rfl,rfl⟩
  rw [gap_nib,(T.axis j).gap_app]

theorem rk_eq [LengthComplete B.R.G] (h : Stroke c j w x u) :
    rk u = (duo T).mass (A.tapeWire w ⊗ₒ X) - rk x := by
  have e := h.gap_eq (top c j w)
  rw [gap,gap,inf_bot_eq,top_inf_eq,rk_bot,sub_zero] at e
  exact e

theorem rad (h : Stroke c j w x u) (p : Nat.Primes) (t : NNReal) :
    Stroke c j t ((duo T).pre (A.rad p t.prop w.prop ▷ₐ X) x)
      ((c.seat A).rad _ p t w u) := by
  rcases h with ⟨d,rfl,rfl⟩
  rw [← (T.axis j).app_pre,rad_nib]
  exact ⟨_,rfl,rfl⟩

theorem height [T.ProductLaws] (h : Stroke c j w x u) :
    (c.seat A).ht _ w u = -T.d j x := by
  rcases h with ⟨d,rfl,rfl⟩
  rw [Tower.ProductLaws.d_axis]; rfl

end Stroke

def paint (c : Backdrop T) (j : Bool) (w : NNReal)
    (x : (duo T).pred (A.tapeWire w ⊗ₒ X)) :
    (c.seat A).Ecut (B.R.ofN X) w :=
  nib c A (off T j x)

theorem paint_stroke [T.ProductLaws] (c : Backdrop T) {i : Bool} (ne : j ≠ i)
    (hx : (T.const i).mem x) :
    Stroke c j w x (paint c j w x) :=
  ⟨_, (axis_off T ne hx).symm,rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
