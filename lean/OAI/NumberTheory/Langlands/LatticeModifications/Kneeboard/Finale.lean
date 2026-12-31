module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.RecessTariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device.BlazonLap

/-!
# From a session to arbitrarily late endpoints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory Limits DG DGCat


open Device Collapse

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {E : Type} [AddCommMonoid E] {m : E → Mark D} {L : C ⟶ D}
  {e f : E} {a b : Mark C}
  {P : Price C.triCat} {Q : Price D.triCat}
  {A : Device (C ⇉ C)}

lemma Lap.blazon {x z : A.Cell} (lap : Lap a b x z) (h : Gantry P Q L m e f a b) :
    Blazon (recessTariff L h.law e) (recessTariff L h.law f) 2 ((x.post 1).pair z) := by
  constructor
  · obtain ⟨_, _, _, h₁, h₂, h₃⟩ := lap.ef
    exact viaOct h₁.1 h₂.1 h₃ lap.noext (h₁.cost _ h.backsA) (h₂.cost _ h.backsB)
  · obtain ⟨_, _, _, h₁, h₂, h₃⟩ := lap.fe
    exact viaOct h₁.1 h₂.1 h₃ lap.noext (h₁.cost _ h.backsB) (h₂.cost _ h.backsA)

lemma Lap.flat {x z : A.Cell} (lap : Lap a b x z) (h : Gantry P Q L m e f a b)
    (Z : C.Obj) : Nonempty (L.obj (z.X.ob Z) ≅ L.obj (x.X.ob Z)) := by
  obtain ⟨_, _, _, h₁, h₂, -⟩ := lap.ef
  obtain ⟨i, -⟩ := h₁.backs h.backsA Z
  obtain ⟨j, -⟩ := h₂.backs h.backsB Z
  obtain ⟨k, -⟩ := h.law.add e f (L.obj (x.X.ob Z))
  exact ⟨j ≪≫ (m f).h.mapIso i ≪≫ k.symm ≪≫ (h.flat _).some⟩

def Offset (C : TriCat) (X Y : C) (n : ℤ) : Prop :=
  Nonempty (X ≅ C.shift Y n)

lemma Offset.post {H : DGCat.{0}} [Stable H] {B : Device H} {x : B.Cell}
    {Y : H.Obj} {n : ℤ} (h : Offset H.triCat x.X Y n) (p : ℤ) :
    Offset H.triCat (x.post p).X Y (n + p) :=
  ⟨(H.shift x.X p).tri_iso.some ≪≫ (TriCat.shift_iso h.some p).some ≪≫
    (H.triCat.shift_add Y n p).some.symm⟩

lemma Offset.returnTo {H : DGCat.{0}} [Stable H] {B : Device H} {x : B.Cell}
    {Y : H.Obj} {n : ℤ} (h : Offset H.triCat x.X Y n) :
    Nonempty ((x.post (-n)).X ≅ Y) := by
  have hh := h.post (-n)
  rwa [Offset, add_neg_cancel, TriCat.shift_zero] at hh

/-- The tariff-dependent input to endpoint iteration is a single-lap
blazon. Only required when starting at a functor displaying as identity.
`Lap.blazon` supplies the standard instance. -/
def LapRule (L : C ⟶ D) (a b : Mark C) (U V : Tariff (C ⇉ C)) : Prop :=
  ∀ {A : Device (C ⇉ C)} {x y : A.Cell},
    (∀ Z, Nonempty (L.obj (x.X.ob Z) ≅ L.obj Z)) →
    Lap a b x y → Blazon U V 2 ((x.post 1).pair y)

variable {U V : Tariff (C ⇉ C)}

lemma Gantry.pavilion (h : Gantry P Q L m e f a b) {act : A.Cell → Prop}
    (rule : LapRule L a b U V)
    (start : ∃ x, act x ∧ x.X = C.eta)
    (step : ∀ x, act x → ∃ y, act y ∧ Lap a b x y) (k : ℕ) :
    ∃ x y : A.Cell, act y ∧
      Offset (C ⇉ C).triCat x.X C.eta (2 * k + 1) ∧
      (∀ Z, Nonempty (L.obj (y.X.ob Z) ≅ L.obj Z)) ∧
      Partners U V 2 x y := by
  induction k with
  | zero =>
    obtain ⟨x, hx, hx'⟩ := start
    obtain ⟨y, hy, lap⟩ := step x hx
    have showX (Z) : Nonempty (L.obj (x.X.ob Z) ≅ L.obj Z) := by
      rw [hx']
      exact ⟨.refl _⟩
    refine ⟨x.post 1, y, hy, ?_, ?_, (rule showX lap).partners⟩
    · rw [Nat.cast_zero, mul_zero, zero_add, ← hx']
      exact ((C ⇉ C).shift x.X 1).tri_iso
    · intro Z
      have hh := lap.flat h Z
      rw [hx'] at hh
      exact hh
  | succ k ih =>
    obtain ⟨x, y, hy, off, showY, ph⟩ := ih
    obtain ⟨z, hz, lap⟩ := step y hy
    obtain ⟨w, hw, lap'⟩ := step z hz
    have showZ (Z) : Nonempty (L.obj (z.X.ob Z) ≅ L.obj Z) :=
      ⟨(lap.flat h Z).some ≪≫ (showY Z).some⟩
    refine ⟨(x.post 1).post 1, w, hw, ?_, ?_, ph.lap (rule showY lap) (rule showZ lap')⟩
    · rw [show (2 : ℤ) * k.succ + 1 = 2 * k + 1 + 1 + 1 by omega]
      exact (off.post 1).post 1
    · exact fun Z => ⟨(lap'.flat h Z).some ≪≫ (showZ Z).some⟩

lemma Gantry.finale (h : Gantry P Q L m e f a b) {act : A.Cell → Prop}
    (rule : LapRule L a b U V)
    (start : ∃ x, act x ∧ x.X = C.eta)
    (step : ∀ x, act x → ∃ y, act y ∧ Lap a b x y) (k : ℕ) :
    ∃ x y : A.Cell,
      Nonempty (x.X ≅ C.eta) ∧
      (∀ Z, Offset D.triCat (L.obj (y.X.ob Z)) (L.obj Z) (-(2 * k + 1))) ∧
      Blazon U V 4 (x.pair y) := by
  obtain ⟨x, y, -, off, flat, ph⟩ := h.pavilion rule start step k
  let n : ℤ := -(2 * k + 1)
  refine ⟨x.post n, y.post n, off.returnTo, ?_, (ph.post n).cancel⟩
  intro Z
  exact ⟨((vertE Z).h ⋙ L.h).mapIso ((C ⇉ C).shift y.X n).tri_iso.some ≪≫
    (((vertE Z).exact.comp (DMap.exact L)).shift y.X n).some ≪≫
    (TriCat.shift_iso (flat Z).some n).some⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
