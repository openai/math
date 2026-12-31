module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay

/-!
# Unrolling total arrows through a pseudofunctor deck quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay

open CategoryTheory Sites Pseudo

variable {k : Type} [CommRing k] {C : Type} [SmallCategory C]
variable {D : Groups C} {P : Pseudo k D.Total} (Q : ∀ i, DeckAt P i) {i j : C}
variable {x y z : (pseudo Q).total.Test}

abbrev raise (x : (pseudo Q).total.Test) : P.total.Test :=
  tot (up Q x.data.fiber)

def send (u : x ⟶ y) : raise Q x ⟶ raise Q y :=
  shift Q u.idx x.data.fiber ≫ (Q _).send u.val

theorem send_arr (f a) : send Q (arr f a : x ⟶ y) =
    shift Q f x.data.fiber ≫ (Q _).send a := rfl

theorem send_id (x) : send Q (𝟙 x) = 𝟙 _ :=
  shift_unit Q _

theorem send_comp (u : x ⟶ y) (v : y ⟶ z) :
    send Q (u ≫ v) = send Q u ≫ send Q v := by
  erw [comp_def u v rfl, send_arr, DeckAt.comp, ← shift_shift_assoc _ _ _ rfl,
    DeckAt.comp, square_assoc]
  exact (Category.assoc ..).symm

theorem send_base (u : x ⟶ y) : baseMap (send Q u) = baseMap u := by
  erw [send, baseMap_comp, base_shift, Category.id_comp, DeckAt.base]; rfl

abbrev unroll : DisplayMap (pseudo Q).total P.total where
  data x := (raise Q x).data
  map' := send Q
  map_id' := send_id Q
  map_comp' := send_comp Q
  base_map' := send_base Q
theorem send_incl {a b : (node Q i).Test} (u : a ⟶ b) :
    send Q (((pseudo Q).incl i).map u) = (Q i).send u := by
  erw [incl_map_def, send_arr, DeckAt.comp, shift_unit_assoc]

theorem send_shift (f : i ⟶ j) (a) :
    send Q ((pseudo Q).shift f a) = shift Q f a := by
  erw [Pseudo.shift, send_arr, DeckAt.id, Category.comp_id]

theorem send_deg (u : x ⟶ y) : deg (send Q u) = u.idx := by
  erw [send, deg_comp, deg_shift, DeckAt.degree, Category.comp_id]

theorem send_surjective : Function.Surjective (@send _ _ _ _ _ _ Q x y) := by
  intro u
  obtain ⟨v,d,e⟩ := factor (deg u) (𝟙 _) u (Category.comp_id _).symm
  obtain ⟨w,rfl⟩ := (Q _).surj (a := push Q (deg u) x.data.fiber)
    (b := y.data.fiber) v d
  exact ⟨arr (deg u) w, e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay
