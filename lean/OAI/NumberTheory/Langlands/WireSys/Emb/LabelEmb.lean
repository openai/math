module

public import OAI.NumberTheory.Langlands.WireLabel

/-! Operations on labels along embeddings. -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Emb
open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C}
  {X Y Z : C} {G : Type*} [MeasurableSpace G] (f : S.Emb T)

theorem cell_label (m : S.Label X G) (D) :
    (f.label m).cell D = f (m.cell D) := rfl

theorem label_injective : Function.Injective (f.label (X := X) (G := G)) :=
  Meter.push_injective (by simp)

@[simp] theorem label_inj {m n : S.Label X G} : f.label m = f.label n ↔ m = n :=
  f.label_injective.eq_iff

@[simp] theorem measure_label (m : S.Label X G) : (f.label m).measure = m.measure := by
  simp [Meter.measure_push]

@[simp] theorem law_label (m : S.Label X G) : (f.label m).law = m.law := by
  simp [Meter.law]

@[simp] theorem id_label (m : S.Label X G) : (Emb.id S).label m = m :=
  Meter.ext fun _ _ ↦ rfl

@[simp] theorem comp_label (g : T.Emb U) (m : S.Label X G) :
    (g.comp f).label m = g.label (f.label m) :=
  Meter.ext fun _ _ ↦ rfl

@[simp] theorem label_iso (m : S.Label X G) (e : IsoA X Y) :
    f.label (m.iso e) = (f.label m).iso e :=
  Meter.ext fun _ _ ↦ f.app_map _ _

@[simp] theorem label_cyl (m : S.Label X G) (Y : C) :
    f.label (m.cyl Y) = (f.label m).cyl Y :=
  Meter.ext fun _ _ ↦ f.app_cyl _ _

@[simp] theorem label_lcyl (m : S.Label Y G) (X : C) :
    f.label (m.lcyl X) = (f.label m).lcyl X :=
  Meter.ext fun _ _ ↦ f.app_lcyl _ _

@[simp] theorem label_cyl12 (m : S.Label (X ⊗ₒ Y) G) (Z : C) :
    f.label (m.cyl12 Z) = (f.label m).cyl12 Z := by
  ext
  simp only [Meter.cell_push, rankHom_apply, rankCyl12_apply, TensorPP.cyl12,
    RawPP.Hom.app_map, app_cyl]

@[simp] theorem label_cyl13 (m : S.Label (X ⊗ₒ Z) G) (Y : C) :
    f.label (m.cyl13 Y) = (f.label m).cyl13 Y := by
  ext
  simp only [Meter.cell_push, rankHom_apply, rankCyl13_apply, TensorPP.cyl13, TensorPP.cyl12,
    RawPP.Hom.app_map, app_cyl]

end OAI.NumberTheory.Langlands.WireSys.Emb
