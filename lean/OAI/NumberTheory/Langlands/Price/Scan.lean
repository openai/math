module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.PriceCuts

/-! Charge-reading for the image of a narrow arrow in a price heart. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}} (P : Price C) {X Y X' Y' : C}
variable {G : Type*} [AddCommGroup G]

/-- Read the image in the heart at `b`. Uses only charge data and a cut.
Defined even when the endpoints aren't in this heart. -/
def readIm (v : C → G) (b : ℝ) (f : X ⟶ Y) : G :=
  v Y - v (P.lower (b + 1) (C.coneObj f))

theorem readIm_eq {v : C → G} (h : IsCharge v) (b : ℝ) {Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.readIm v b f = v Y - v (P.lower (b + 1) Z) := by
  obtain ⟨_,u⟩ := C.coneObj_tri f
  rw [readIm, h.iso (P.lower_iso (b+1) (u.cone_iso t).choose).some]

theorem readIm_iso {v : C → G} (h : IsCharge v) (b : ℝ)
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ≅ X') (c : Y ≅ Y') (sq : f ≫ c.hom = a.hom ≫ f') :
    P.readIm v b f = P.readIm v b f' := by
  obtain ⟨g,t⟩ := C.coneObj_tri f
  have t' : C.tri f' (c.inv ≫ g) := t.of_iso a c (Iso.refl _) sq
  rw [P.readIm_eq h b t, P.readIm_eq h b t', h.iso c]

variable {P} {D : TriCat.{0}} {Q : Price D}

theorem readIm_map {F : C ⥤ D} (hF : C.Exact F)
    (cuts : ∀ {b A X B}, P.IsCut b A X B →
      Q.IsCut b (F.obj A) (F.obj X) (F.obj B))
    {v : C → G} {w : D → G} (hw : IsCharge w)
    (comm : ∀ X, w (F.obj X) = v X) (b : ℝ) (f : X ⟶ Y) :
    Q.readIm w b (F.map f) = P.readIm v b f := by
  obtain ⟨g,t⟩ := C.coneObj_tri f
  rw [Q.readIm_eq hw b (hF t),
    hw.iso (cuts (P.cut (b+1) _)).lower.some, comm, comm]
  rfl

theorem readIm_Z_map {F : C ⥤ D} {r : ℝ} (hF : C.Exact F)
    (high : ∀ ⦃p X⦄, P.High p X → Q.High p (F.obj X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low p (F.obj X))
    (comm : ∀ X, Q.Z (F.obj X) = r * P.Z X) (b : ℝ) (f : X ⟶ Y) :
    Q.readIm Q.Z b (F.map f) = r * P.readIm P.Z b f := by
  have cuts : ∀ {b A X B}, P.IsCut b A X B →
      Q.IsCut b (F.obj A) (F.obj X) (F.obj B) :=
    fun h => ⟨high h.high, low h.low, h.ext.map hF⟩
  rw [readIm_map (v := fun X => r * P.Z X) hF cuts Q.isCharge comm,
    readIm, readIm, mul_sub]

end OAI.NumberTheory.Langlands.Price
