module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Modify

/-!
# The modified kit
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] (A B : W.Bundle)


@[implicit_reducible]
def expanded : Kit wt where
  pos := W.pos
  C := W.C
  H := W.H
  motion := W.motion
  unit := W.unit
  cFull := W.cFull
  cBounded := W.cBounded
  hFull := W.hFull
  hBounded := W.hBounded
  Label := W.Coat
  d c := c.bundle.deg
  prod c d := ⟨_,_,(c.bundle.prod d.bundle).coat⟩
  Arrow c d := R.Wire c.bundle d.bundle

instance : R.expanded.Law where
  has := by
    obtain ⟨F,⟨a⟩⟩ := Kit.Law.has (K:=R.kit)
    exact ⟨F,⟨⟨F.base,Eventually.of_forall fun _ => rfl,a⟩⟩⟩
  rank_red c := R.rank_red (Coat.bundle c)
  red_top c := R.red_top (Coat.bundle c)
  red_bot c := R.red_bot (Coat.bundle c)
  d_bot c := R.deg_bot (Coat.bundle c)
  good_top c := R.good_top (Coat.bundle c)
  bdd c := R.deg_bdd (Coat.bundle c)
  usc c := R.usc (Coat.bundle c)
  id c := R.id (Coat.bundle c)
  zero _ _ := R.zero _ _
  comp h k := Wire.comp h k
  add := Wire.add
  neg := Wire.neg
  fst c d := R.fst (Coat.bundle c) (Coat.bundle d)
  snd c d := R.snd (Coat.bundle c) (Coat.bundle d)
  inl c d := R.inl (Coat.bundle c) (Coat.bundle d)
  inr c d := R.inr (Coat.bundle c) (Coat.bundle d)
  sends := Wire.sends
  carries := Wire.carries
  rebate := Wire.rebate

include R

theorem deg_prod (X Y) :
    (A.prod B).deg (X.prod Y) = A.deg X + B.deg Y :=
  Kit.d_prod (K:=R.expanded) A.coat B.coat X Y

theorem red_prod (v X Y) :
    (A.prod B).red v (X.prod Y) = (A.red v X).prod (B.red v Y) :=
  Kit.red_prod (K:=R.expanded) A.coat B.coat v X Y

namespace Wire
variable {R A B} {f : A.obj ⟶ₒ B.obj} {g : ∀ v, A.loc v ⟶ₜ B.loc v}

theorem grade (h : R.Wire A B f g) (X Y) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) :=
  Kit.Arrow.grade (K:=R.expanded) (a:=A.coat) (b:=B.coat) h X Y

theorem map (h : R.Wire A B f g) (X) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) :=
  Kit.Arrow.map (K:=R.expanded) (a:=A.coat) (b:=B.coat) h X

theorem inject (h : R.Wire A B f g) (X) (hi : X ⊓ f.ker = ⊥) :
    A.deg X ≤ B.deg (f.map X) := by
  simpa only [hi, R.deg_bot, zero_add] using h.map X

end Wire
end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
