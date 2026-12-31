module

public import OAI.NumberTheory.Langlands.LocalFlip
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Feeding opposite wires through local models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac WindowOp

variable {C : Ac} [Abel C]
namespace FB

section
variable [Tau C]

theorem obj_hext {X Y : FB C} (h : ∀ d, win d X = win d Y)
    (h' : ∀ {a b} (le : a ≤ b), HEq (down X le) (down Y le)) : X = Y := by
  obtain ⟨x, kx, _, _, _, _⟩ := X
  obtain ⟨y, ky, _, _, _, _⟩ := Y
  obtain rfl : x = y := funext h
  obtain rfl : @kx = @ky := by
    funext a b le
    exact eq_of_heq (h' le)
  rfl

theorem mor_hext {X Y X' Y' : FB C} (hx : X = X') (hy : Y = Y')
    {f : Mor X Y} {g : Mor X' Y'} (h : ∀ d, HEq ((win d).map f) ((win d).map g)) :
    HEq f g := by
  subst X'; subst Y'
  exact heq_of_eq (ext fun d => eq_of_heq (h d))

theorem iso_hext {X Y X' Y' : FB C} (hx : X = X') (hy : Y = Y')
    {f : IsoA X Y} {g : IsoA X' Y'} (h : ∀ d, HEq ((win d).map f.hom) ((win d).map g.hom)) :
    HEq f g := by
  subst X'; subst Y'
  exact heq_of_eq (IsoA.ext (ext fun d => eq_of_heq (h d)))

end

theorem bothFlips_eq [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] [Abel C.op] :
    bothFlips = TFun.id (FB C) := by
  have e (X : FB C) : bothFlips X = X :=
    obj_hext (fun _ => rfl) (fun le => heq_of_eq (congrArg Mor.unop (up_onOp X le)))
  apply TFun.hext e
  · intro X Y f
    exact mor_hext (e X) (e Y) (fun _ => .rfl)
  · intro X Y
    exact iso_hext (congrArg₂ (· ⊗ₒ ·) (e X) (e Y)) (e _) (fun d =>
      heq_of_eq (win_both_mul X Y d))
  · exact iso_hext rfl (e _) (fun d => heq_of_eq (win_both_unit d))

end FB

namespace Low

private theorem seq_assoc {M N P Q : Ac} [Tensor M] [Tensor N] [Tensor P] [Tensor Q]
    (f : TFun M N) (g : TFun N P) (k : TFun P Q) :
    (f.seq g).seq k = f.seq (g.seq k) := by
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl) ?_ ?_
  · intro X Y
    refine heq_of_eq (IsoA.ext ?_)
    change _ ≫ₐ k.map (_ ≫ₐ _) = (_ ≫ₐ _) ≫ₐ k.map _
    rw [AF.map_seq, Mor.seq_assoc]
    rfl
  · refine heq_of_eq (IsoA.ext ?_)
    change _ ≫ₐ k.map (_ ≫ₐ _) = (_ ≫ₐ _) ≫ₐ k.map _
    rw [AF.map_seq, Mor.seq_assoc]
    rfl

variable [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] [Abel C.op]
  {M N : Ac} [Tensor M] [Tensor N]

@[instance_reducible]
def flip (F : TFun M (FB C)) : TFun M.op (FB C.op) :=
  F.op.seq FB.flip

@[instance_reducible]
def unflip (F : TFun M (FB C.op)) : TFun M.op (FB C) :=
  F.op.seq FB.unflip

theorem unflip_flip (F : TFun M (FB C)) :
    unflip (flip F) = (F : TFun M.op.op (FB C)) := by
  change (F.seq FB.flip.op).seq FB.unflip = F
  erw [seq_assoc]
  change F.seq FB.bothFlips = _
  rw [FB.bothFlips_eq]
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl) (fun X Y => ?_) ?_
  · exact heq_of_eq (IsoA.ext (Mor.aid_seq (F.mul X Y).hom))
  · exact heq_of_eq (IsoA.ext (Mor.aid_seq F.unit.hom))

theorem unflip_seq (W : TFun M N) (F : TFun N (FB C.op)) :
    unflip (W.seq F) = W.op.seq (unflip F) :=
  seq_assoc W.op F.op FB.unflip

theorem flip_seq (W : TFun M N) (F : TFun N (FB C)) :
    flip (W.seq F) = W.op.seq (flip F) :=
  seq_assoc W.op F.op FB.flip

end Low
end OAI.NumberTheory.Langlands
