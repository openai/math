module

public import OAI.NumberTheory.Langlands.Recording.Shear
public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.AbelBipro

/-! Composing arrays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A B D E : Room I C}

def chain (f : A.Arr B) (g : B.Arr D) : A.Arr D :=
  fun i j => f i j ≫ₐ g i j

scoped infixr:80 " ≫ₛ " => chain

theorem chain_apply (f : A.Arr B) (g : B.Arr D) (i j) :
    (f ≫ₛ g) i j = f i j ≫ₐ g i j := rfl

@[simp] theorem assoc (f : A.Arr B) (g : B.Arr D) (h : D.Arr E) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ g ≫ₛ h := funext fun _ => funext fun _ => Mor.seq_assoc ..

@[simp] theorem id_chain (f : A.Arr B) : A.id ≫ₛ f = f :=
  funext fun _ => funext fun _ => Mor.aid_seq _

@[simp] theorem chain_id (f : A.Arr B) : f ≫ₛ B.id = f :=
  funext fun _ => funext fun _ => Mor.seq_aid _

@[simp] theorem zero_chain (f : B.Arr D) : (0 : A.Arr B) ≫ₛ f = 0 :=
  funext fun _ => funext fun _ => Mor.zero_seq ..

@[simp] theorem chain_zero (f : A.Arr B) : f ≫ₛ (0 : B.Arr D) = 0 :=
  funext fun _ => funext fun _ => Mor.seq_zero ..

theorem add_chain (x y : A.Arr B) (f : B.Arr D) :
    (x + y) ≫ₛ f = x ≫ₛ f + y ≫ₛ f :=
  funext fun _ => funext fun _ => Mor.add_seq ..

theorem chain_add (f : A.Arr B) (x y : B.Arr D) :
    f ≫ₛ (x + y) = f ≫ₛ x + f ≫ₛ y :=
  funext fun _ => funext fun _ => Mor.seq_add ..

theorem sub_chain (x y : A.Arr B) (f : B.Arr D) :
    (x - y) ≫ₛ f = x ≫ₛ f - y ≫ₛ f :=
  funext fun _ => funext fun _ => Mor.sub_seq ..

theorem chain_sub (f : A.Arr B) (x y : B.Arr D) :
    f ≫ₛ (x - y) = f ≫ₛ x - f ≫ₛ y :=
  funext fun _ => funext fun _ => Mor.seq_sub ..

@[simp] theorem neg_chain (x : A.Arr B) (f : B.Arr D) :
    (-x) ≫ₛ f = -(x ≫ₛ f) :=
  funext fun _ => funext fun _ => Mor.neg_seq ..

@[simp] theorem chain_neg (f : A.Arr B) (x : B.Arr D) :
    f ≫ₛ (-x) = -(f ≫ₛ x) :=
  funext fun _ => funext fun _ => Mor.seq_neg ..

theorem sum_chain {J : Type} (s : Finset J) (x : J → A.Arr B) (f : B.Arr D) :
    (∑ j ∈ s, x j) ≫ₛ f = ∑ j ∈ s, x j ≫ₛ f :=
  map_sum (AddMonoidHom.mk' (· ≫ₛ f) (fun _ _ => add_chain ..)) x s

theorem chain_sum {J : Type} (s : Finset J) (f : A.Arr B) (x : J → B.Arr D) :
    f ≫ₛ (∑ j ∈ s, x j) = ∑ j ∈ s, f ≫ₛ x j :=
  map_sum (AddMonoidHom.mk' (f ≫ₛ ·) (chain_add f)) x s

def Local (f : A.End) : Prop := ∃ l, f = A.ofLeft l

theorem Local.id (A : Room I C) : Local A.id :=
  ⟨fun _ => aid _, funext fun i => funext fun j => ((tRight (A.right j)).map_aid (A.left i)).symm⟩

theorem Local.zero : Local (0 : A.End) :=
  ⟨fun _ => 0, funext fun _ => funext fun j => ((tRight (A.right j)).map_zero ..).symm⟩

def Back (f g : A.End) : Prop := f ≫ₛ g = A.id ∧ g ≫ₛ f = A.id

theorem Back.symm {f g : A.End} (h : Back f g) : Back g f := And.symm h

theorem Back.auto {f g : A.End} (h : Back f g) : A.Auto f :=
  fun _ _ => ⟨_, congrFun (congrFun h.1 _) _, congrFun (congrFun h.2 _) _⟩

theorem Back.id (A : Room I C) : Back A.id A.id := ⟨id_chain _, id_chain _⟩

theorem auto_chain {f g : A.End} (hf : A.Auto f) (hg : A.Auto g) : A.Auto (f ≫ₛ g) :=
  fun i j => (hf i j).seq (hg i j)

end OAI.NumberTheory.Langlands.Recording.Console
