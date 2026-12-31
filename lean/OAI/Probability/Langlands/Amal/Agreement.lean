module

public import OAI.Probability.Langlands.Amal.Sections
import OAI.NumberTheory.Langlands.WirePlaceLabel

/-!
# Two agreement calculations

Always place tensor factors into *separate* positions.
-/

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands
open Ctx Meter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {R W : C} {V : Type} [MeasurableSpace V]

section Emb

variable {X Y Z T : Ctx C} {m : S.Label (X.eval id) V} {n : S.Label (Y.eval id) V}
  {e : X.Emb Z} {f : Y.Emb Z} {a : X.Emb T} {b : Y.Emb T}

/-- Continue an equality of placements in a larger context. -/
private theorem along (h : m.place e id = n.place f id) (g : Z.Emb T)
    (ha : e.trans g = a) (hb : f.trans g = b) :
    m.place a id = n.place b id := by
  rw [← ha, ← hb, ← place_place, ← place_place, h]

end Emb

/-- A label on R × W independent of each factor is constant (nonzero mass). -/
public theorem solo_const [S.Independent] [MeasurableEq V] (hr : 0 < S.mass R) (hw : 0 < S.mass W)
    {m : S.Label (R ⊗ₒ W) V} (h : Agree m m) (hh : m.cyl12 W = m.cyl13 W) :
    ∃ a, m = Meter.const _ a := by
  have hp : 0 < S.mass (R ⊗ₒ W) := by
    rw [WireSys.mass_tensor]
    exact mul_pos hr hw
  suffices he : m.cyl (R ⊗ₒ W) = m.lcyl (R ⊗ₒ W) by
    obtain ⟨a,h₁,_⟩ := Meter.const_replica hp hp he
    exact ⟨_,h₁⟩
  let x := leaf R
  let y := leaf W
  let z := x.pair y
  have a : m.place (.pair (.refl x) (.inl y y)) id =
      m.place (.pair (.refl x) (.inr y y)) id := by
    rw [place_12, place_13]; exact hh
  have b : m.place (.pair (.refl x) (.inr x y)) id =
      m.place (.inr x z) id := by
    rw [place_13, place_inr]; exact h
  suffices he : m.place (.inl z z) id = m.place (.inr z z) id by
    rw [place_inl, place_inr] at he; exact he
  calc
    _ = m.place (.pair (.inl x y) (.inr x y)) id := by
      apply along a ((Iso.assoc x y y).symm.emb.trans (.pair (.refl z) (.inr x y))) <;>
        exact Emb.ext (by rintro (_|_) <;> rfl)
    _ = _ := by
      apply along b (.pair (.inl x y) (.refl z)) <;>
        exact Emb.ext (by rintro (_|_) <;> rfl)

public theorem Agree.left {U : C} {m : S.Label (R ⊗ₒ W) V} {n : S.Label (U ⊗ₒ W) V}
    (h : Agree m n) (hr : 0 < S.mass R) (hu : 0 < S.mass U) (hw : 0 < S.mass W) :
    Agree m m := by
  let x := leaf R
  let y := leaf W
  let z := leaf U
  let t := x.pair (x.pair (z.pair y))
  have ht : 0 < S.mass (t.eval id) := by
    change 0 < S.mass (R ⊗ₒ R ⊗ₒ U ⊗ₒ W)
    rw [WireSys.mass_tensor, WireSys.mass_tensor, WireSys.mass_tensor]
    exact mul_pos hr (mul_pos hr (mul_pos hu hw))
  have a : m.place (.pair (.refl x) (.inr z y)) id = n.place (.inr x (z.pair y)) id := by
    rw [place_13, place_inr]; exact h
  suffices he : m.place (.pair (.refl x) (.inr x y)) id = m.place (.inr x (x.pair y)) id by
    rw [place_13, place_inr] at he; exact he
  let e : Emb (x.pair (x.pair y)) t :=
    .pair (.refl _) (.pair (.refl _) (.inr ..))
  suffices he :
      (m.place (.pair (.refl x) (.inr x y)) id).place e id =
      (m.place (.inr x (x.pair y)) id).place e id by
    exact Meter.push_injective (S.rankPlace_pos e ht) he
  rw [place_place, place_place]
  trans n.place ((Emb.inr x (z.pair y)).trans (.inr x _)) id
  · apply along a (.pair (.refl x) (.inr x _)) <;>
      exact Emb.ext (by rintro (_|_) <;> rfl)
  · symm
    apply along a (.inr x _) <;>
      exact Emb.ext (by rintro (_|_) <;> rfl)

end OAI.Probability.Langlands.Amal
