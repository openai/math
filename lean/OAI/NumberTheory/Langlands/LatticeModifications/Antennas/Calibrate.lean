module

import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Short

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Extend
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Yoke.PinFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Launch

/-! # Calibrating through a yoke -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Probe Emission

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {P : Price A.triCat} {Q : Price B.triCat} {F : A ⟶ B}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}
variable {G H : Graph} {X : G.Rep A.Obj} {Y : H.Rep B.Obj}
variable {j : Light A M d} {k : Light B M d}
variable {R : Roll G (Line ℚ d) M.C.Obj}

abbrev View (X : G.Rep A.Obj) (j : Light A M d) :=
  (X.post j.h).post (M.portrait d).view

abbrev ViewAlong (X : G.Rep A.Obj) (F : A ⟶ B) (k : Light B M d) :=
  (X.post (F.h ⋙ k.h)).post (M.portrait d).view

abbrev Tick (M : Metal) (d : σ → ℕ) (t : Line ℚ d) : (M.probe d).Obj ⥤ M.C.Obj :=
  (M.portrait d).view ⋙ (evaluation _ _).obj t

variable [PricingAPI] [PrismLaw]
variable {a b r : ℝ}

/-- A comparison calibration witness, as equation touched at every
live old spot where its coordinate identification is specified. -/
def Calibrates (x : R.Frame (View X j))
    (y : R.Frame (ViewAlong X F k)) (e : j.h ≅ F.h ⋙ k.h) : Prop :=
  ∀ i t h, (Tick M d t).map (e.hom.app (X.obj i)) ≫ ((y.vertex i).iso t h).hom =
    ((x.vertex i).iso t h).hom

variable (m : M.Good) {v : σ → ℂ}

theorem Cord.calibrates (w : Cord P X) (f : F.Shows P Q r)
    (src : j.Shows P (M.tariff m d v) a) (tgt : k.Shows Q (M.tariff m d v) b)
    (pos : (M.portrait d).Positive R)
    (x : R.Frame (View X j)) (y : R.Frame (ViewAlong X F k)) :
    ∃ e, Calibrates x y e := by
  have cp : (M.tariff m d v).Complete :=
    Probe.complete d ⟨_,m.complete⟩ v
  have ex : Across.Extends X j.h (F.h ⋙ k.h) :=
    Across.post (w cp src (f.trans tgt)
      (lit_short m (fun i => (PrismLaw.clean d m).lit pos (x.vertex i)))) (Iso.refl _) (F.hComp k)
  obtain ⟨p,h⟩ := (PrismLaw.clean d m).agree pos x y
  obtain ⟨e,z⟩ := ex p
  exact ⟨e,fun i t k => by rw [z]; exact h i t k⟩

variable {S : Signal G H} {R' : Roll H (Line ℚ d) M.C.Obj}

omit [PricingAPI] [PrismLaw] in
private theorem row {C : Type} [Category C] {a b c d e : C}
    {p : a ⟶ b} {q : b ⟶ c} {u : c ⟶ d} {v : a ⟶ e} {i : e ≅ d}
    (h : p ≫ q ≫ u ≫ i.inv = v ≫ 𝟙 _) : (p ≫ q) ≫ u = v ≫ i.hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, Category.assoc, h, Category.comp_id]

theorem Cord.yield (w : Cord P X) (f : F.Shows P Q r)
    (src : j.Shows P (M.tariff m d v) a) (tgt : k.Shows Q (M.tariff m d v) b)
    (pos : (M.portrait d).Positive R)
    (pos' : (M.portrait d).Positive R')
    (x : R.Frame (View X j)) (y : R'.Frame (View Y k))
    (full : S.Full) (z : S.Yoke R R') (c : S.Carry (X.post F.h) Y) :
    ∃ e : j.h ≅ F.h ⋙ k.h, ∀ i t h h',
      (Tick M d t).map (e.hom.app (X.obj i) ≫ k.h.map (c.iso i).hom)
        ≫ ((y.vertex _).iso t h').hom =
      ((x.vertex i).iso t h).hom ≫ (z.iso i t h h').hom := by
  obtain ⟨e,g⟩ := w.calibrates m f src tgt (Signal.positive S pos pos')
    (x.restrict (R.matchTrim _))
    (z.shift full (c.post (k.h ⋙ (M.portrait d).view)) y)
  refine ⟨e,fun i t h h' => ?_⟩
  have n := g i t ⟨h,h'⟩
  rw [Functor.map_comp]
  exact row n
