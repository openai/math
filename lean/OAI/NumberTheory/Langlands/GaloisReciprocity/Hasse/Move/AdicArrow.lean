module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicSupport

/-!
# Total arrows of adic coefficients

For Hasse finite torsor change of space lemma. Plain structure
to keep typing strict, including over non-defeq commutative squares.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory

variable {ℓ : ℕ} {S : Site} {X Y Z W : Spc}

structure Move (A : Adic ℓ S X) (B : Adic ℓ S Y) where
  f : Y ⟶ X
  map : (A.pull f).Hom B

namespace Move
variable {A : Adic ℓ S X} {B : Adic ℓ S Y} {C : Adic ℓ S Z} {D : Adic ℓ S W}

def comp (a : Move A B) (b : Move B C) : Move A C :=
  ⟨b.f ≫ a.f, b.map.comp (a.map.pull b.f)⟩

lemma assoc (a : Move A B) (b : Move B C) (c : Move C D) :
    (a.comp b).comp c = a.comp (b.comp c) := rfl

def over {B : Adic ℓ S X} (a : A.Hom B) : Move A B := ⟨𝟙 _,a⟩

def cart (A : Adic ℓ S X) (u : Y ⟶ X) : Move A (A.pull u) := ⟨u,(A.pull u).id⟩

def H (a : Move A B) (m) : (A.H m).Hom (B.H m) :=
  (a.map.H m).comp (A.pullH a.f m)

lemma H_cart (A : Adic ℓ S X) (u : Y ⟶ X) (m) : (cart A u).H m = A.pullH u m := by
  rw [cart,H]
  simp only [Adic.id_H]
  rfl

lemma H_over {B : Adic ℓ S X} (a : A.Hom B) (m) : (over a).H m = a.H m := by
  rw [over,H]
  simp only [Adic.pullH_id]
  rfl

private lemma paste {U V W₁ U' V' W' : Tower ℓ}
    {i : U.Hom V} {f : V.Hom W₁}
    {j : V.Hom U'} {k : W₁.Hom V'}
    {g : U'.Hom V'} {b : V'.Hom W'}
    {c : U.Hom U'} {d : U'.Hom W'}
    (hd : d = b.comp g) (hc : j.comp i = c) (hs : k.comp f = g.comp j) :
    d.comp c = (b.comp k).comp (f.comp i) := by
  rw [hd, ← hc]
  exact congrArg (fun t => (b.comp t).comp i) hs.symm

lemma H_comp (a : Move A B) (b : Move B C) (m) :
    (a.comp b).H m = (b.H m).comp (a.H m) := by
  exact paste (b.map.comp_H (a.map.pull b.f) m)
    (A.pullH_pullH a.f b.f m) (a.map.pullH b.f m)

lemma map_inj (f : Y ⟶ X) :
    Function.Injective (Move.mk (A := A) (B := B) f) := by
  intro a b h
  cases h
  rfl

def factor (a : Move A C) (u : Y ⟶ X) (v : Z ⟶ Y) (w : v ≫ u = a.f) :
    ((A.pull u).pull v).Hom C :=
  show (A.pull (v ≫ u)).Hom C from w.symm ▸ a.map

lemma cart_factor (a : Move A C) (u : Y ⟶ X) (v : Z ⟶ Y) (w : v ≫ u = a.f) :
    (cart A u).comp ⟨v,a.factor u v w⟩ = a := by
  rcases a with ⟨f,a⟩
  change v ≫ u = f at w
  subst f
  rfl


lemma cart_inj (A : Adic ℓ S X) (u : Y ⟶ X) {a b : Move (A.pull u) C}
    (hf : a.f = b.f) (h : (cart A u).comp a = (cart A u).comp b) : a = b := by
  rcases a with ⟨v,a⟩
  rcases b with ⟨w,b⟩
  change v = w at hf
  subst w
  exact congrArg _ (show a = b from
    map_inj (A := A) (B := C) (v ≫ u) (a₁ := a) (a₂ := b) h)

def vert (A : Adic ℓ S X) (u : Y ⟶ X) (g : Y ⟶ Y) (w : g ≫ u = u) :
    Move (A.pull u) (A.pull u) := ⟨g, (cart A u).factor u g w⟩

lemma cart_vert (A : Adic ℓ S X) (u : Y ⟶ X) (g : Y ⟶ Y) (w : g ≫ u = u) :
    (cart A u).comp (vert A u g w) = cart A u :=
  cart_factor ..

def ev (B : Adic ℓ S Y) (f : Y ⟶ X) : Move (B.image f 0) B :=
  ⟨f,B.review f⟩

lemma ev_inj (B : Adic ℓ S Y) (f : Y ⟶ X) {a b : A.Hom (B.image f 0)}
    (h : (over a).comp (ev B f) = (over b).comp (ev B f)) :
    a = b := by
  rw [← A.adjoint_of_review f a, ← A.adjoint_of_review f b]
  exact congrArg _ (map_inj f h)


def unit (ℓ) (S) (f : Y ⟶ X) : Move (Adic.unit ℓ S X) (Adic.unit ℓ S Y) :=
  cart _ f

lemma unit_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    (unit ℓ S f).comp (unit ℓ S g) = unit ℓ S (g ≫ f) := rfl

section
variable (ℓ S) (π : Y ⟶ X)
local notation "𝟣" => Adic.unit ℓ S Y
local notation "P" => Adic.image (Adic.unit ℓ S Y) π 0

/-- Action on direct image by an endomorphism over X. -/
def act (g : Y ⟶ Y) (w : g ≫ π = π) : (P).Hom P :=
  (P).adjoint π (((ev 𝟣 π).comp (unit ℓ S g)).factor (𝟙 X) π w.symm)

lemma act_ev (g : Y ⟶ Y) (w : g ≫ π = π) :
    (over (act ℓ S π g w)).comp (ev 𝟣 π) = (ev 𝟣 π).comp (unit ℓ S g) := by
  refine Eq.trans ?_ (cart_factor ((ev 𝟣 π).comp (unit ℓ S g)) (𝟙 X) π w.symm)
  exact congrArg (Move.mk π) ((P).review_adjoint π _)

lemma act_id : act ℓ S π (𝟙 _) rfl = (P).id :=
  ev_inj 𝟣 π (act_ev ..)


lemma act_comp (g h : Y ⟶ Y) (wg : g ≫ π = π) (wh : h ≫ π = π) :
    act ℓ S π (g ≫ h) (by rw [Category.assoc,wh,wg]) =
      (act ℓ S π g wg).comp (act ℓ S π h wh) := by
  apply ev_inj 𝟣 π
  rw [act_ev]
  change _ = ((over (act ℓ S π h wh)).comp (over (act ℓ S π g wg))).comp _
  rw [assoc, act_ev, ← assoc, act_ev, assoc, unit_comp]

variable (u : Z ⟶ X) (v : W ⟶ Y) (p : W ⟶ Z) (w : p ≫ u = v ≫ π)

/-- Evaluation after base change. -/
def eval (w : p ≫ u = v ≫ π) : Move ((P).pull u) (Adic.unit ℓ S W) :=
  ⟨p, ((ev 𝟣 π).comp (unit ℓ S v)).factor u p w⟩

local notation "r" => eval ℓ S π u v p w

include w

lemma cart_eval : (cart P u).comp r = (ev 𝟣 π).comp (unit ℓ S v) :=
  cart_factor ..

lemma eval_vert (a : Z ⟶ Z) (b : W ⟶ W) (ha : a ≫ u = u) (hb : b ≫ v = v)
    (sq : b ≫ p = p ≫ a) :
    (vert P u a ha).comp r = (r).comp (unit ℓ S b) := by
  apply cart_inj P u
  · exact sq.symm
  rw [← assoc, cart_vert, cart_eval, ← assoc (cart P u), cart_eval, assoc, unit_comp, hb]


lemma eval_act (g : Y ⟶ Y) (hg : g ≫ π = π) (b : W ⟶ W)
    (hb : b ≫ p = p) (sq : b ≫ v = v ≫ g) :
    (over ((act ℓ S π g hg).pull u)).comp r = (r).comp (unit ℓ S b) := by
  apply cart_inj P u
  · exact hb.symm
  have h : (cart P u).comp (over ((act ℓ S π g hg).pull u)) =
      (over (act ℓ S π g hg)).comp (cart P u) := rfl
  rw [← assoc, h, assoc, cart_eval, ← assoc, act_ev,
    ← assoc (cart P u), cart_eval, assoc, unit_comp, assoc, unit_comp, sq]

end
end Move
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
