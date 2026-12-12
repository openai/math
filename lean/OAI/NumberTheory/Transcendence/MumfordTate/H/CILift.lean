module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIEquiv

/-! # Scheme maps attached to projective changes of coordinates -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
open PSpace

variable {P : Format} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

@[reassoc] lemma cart_comp {f : Eqns P R} {f' : Eqns P S} {f'' : Eqns P T}
    {a : R →+* S} {b : S →+* T} {c : R →+* T} (eq : b.comp a = c)
    (e : f.map a = f') (e' : f'.map b = f'') (e'' : f.map c = f'') :
    (f'.cart b e').hom ≫ (f.cart a e).hom = (f.cart c e'').hom := by
  rw [← cancel_mono f.ι.hom, Category.assoc, ← f.comm_cart, ← f.comm_cart,
    ← Category.assoc, ← f'.comm_cart, Category.assoc, ← eq, Sp.map_comp, relCart_comp]
  rfl

@[simp] lemma cart_id (f : Eqns P R) :
    (f.cart (.id _) f.map_id).hom = 𝟙 _ := by
  rw [← cancel_mono f.ι.hom, ← f.comm_cart, Sp.map_id, relCart_id]
  simp

namespace Lift

variable {f f' f'' : Eqns P R} {g g' : GL P.J R} (h : f.Lift f' g)

def iso : f.scheme ≅ f'.scheme := h.choose

lemma sq : f.ι ≫ relGL g = h.iso.hom ≫ f'.ι := h.choose_spec

lemma hom_eq_iff {u : f.scheme ⟶ f'.scheme} :
    h.iso.hom = u ↔ f.ι ≫ relGL g = u ≫ f'.ι := by
  rw [h.sq, cancel_mono]

lemma refl_hom (f : Eqns P R) : (Lift.refl f).iso.hom = 𝟙 _ := by
  rw [hom_eq_iff, relGL_one, Category.comp_id, Category.id_comp]

lemma trans_hom (h' : f'.Lift f'' g') :
    (h.trans h').iso.hom = h.iso.hom ≫ h'.iso.hom := by
  rw [hom_eq_iff, relGL_mul, ← Category.assoc, h.sq, Category.assoc, h'.sq, Category.assoc]

lemma symm_hom : h.symm.iso.hom = h.iso.inv := by
  rw [hom_eq_iff, ← cancel_epi h.iso.hom, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← h.sq, Category.assoc, relGL_comp_inv, Category.comp_id]

include h in
lemma of_scalar (u : Rˣ) (e : u.val • g.val = g'.val) : f.Lift f' g' :=
  ⟨h.iso, by rw [← relGL_eq_of_scalar u e, h.sq]⟩

variable (a : R →+* S) {f₁ f₁' : Eqns P S} {g₁ : GL P.J S}
  (e : f.map a = f₁) (e' : f'.map a = f₁') (eg : GeneralLinearGroup.map a g = g₁)

include h e e' eg in
lemma map_eq : f₁.Lift f₁' g₁ := by subst_vars; exact h.map a

include eg in
lemma map_comm (h₁ : f₁.Lift f₁' g₁) :
    (f.cart a e).Comm (f'.cart a e') h₁.iso.hom h.iso.hom := by
  subst g₁
  have hp := (f.comm_cart a e).comp (relCart_comm_relGL g a)
  rw [h.sq, h₁.sq] at hp
  rw [SFT.Cart.Comm, ← cancel_mono f'.ι.hom, Category.assoc, Category.assoc,
    ← f'.comm_cart, ← Category.assoc]
  exact hp

end Lift
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
