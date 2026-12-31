module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Gantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Cost
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Tariffs from displayed recession
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory Limits DG DGCat


open Collapse
variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {E : Type} [AddCommMonoid E] {m : E → Mark D}

lemma kill_shift (m : Mark D) (X : D.Obj) (n : ℤ) :
    m.arrow (D.triCat.shift X n) = 0 ↔ m.arrow X = 0 := by
  refine TriCat.shift_ind (p := fun n => m.arrow (D.triCat.shift X n) = 0 ↔ m.arrow X = 0)
    (by rw [TriCat.shift_zero]) (fun n => ?_) n
  rw [m.zero_susp (D.triCat.susp_shift X n)]

lemma kill_isoShift (m : Mark D) {X Y : D.Obj} {n : ℤ}
    (h : Nonempty (Y ≅ D.triCat.shift X n)) :
    m.arrow Y = 0 ↔ m.arrow X = 0 :=
  (m.zero_iso h.some).trans (kill_shift ..)

section
variable {ι : Type}

def viaTariff (F : ι → (C.Obj ⥤ D.Obj)) (hf : ∀ i, Exact (F i))
    (hm : Mark.Law m) (e : E) : Tariff C where
  pays k X := ∀ i, (m (k • e)).arrow ((F i).obj X) = 0
  zero _ i := ((hf i).isZero (isZero_zero _)).eq_of_src ..
  raised := by
    intro X k l h hle i
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨j, hj⟩ := hm.add (k • e) (p • e) ((F i).obj X)
    rw [add_smul, ← cancel_mono j.hom, hj, h i, zero_comp, zero_comp]
  shift n k X := by
    refine forall_congr' (fun i => kill_isoShift _ (n := n) ⟨?_⟩)
    exact (F i).mapIso (C.shift X n).tri_iso.some ≪≫ ((hf i).shift X n).some
  combine := by
    intro X Y Z k f g a b h h' htot i
    let := (hf i).additive
    rw [← Category.id_comp ((m (k • e)).arrow _), ← (F i).map_id, ← htot, Functor.map_add,
      Functor.map_comp, Functor.map_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
      (m _).naturality ((F i).map a), (m _).naturality ((F i).map b), h i, h' i]
    simp
  triangle := by
    intro X Y Z k l f g t h h' i
    have w : (F i).map f ≫ (m (k • e)).arrow _ = 0 := by
      rw [(m _).naturality, h i, zero_comp]
    obtain ⟨u, hu⟩ := TriCat.tri.desc (hf i t) w
    obtain ⟨j, hj⟩ := hm.add (k • e) (l • e) ((F i).obj Y)
    rw [add_smul, ← cancel_mono j.hom, hj, ← hu, Category.assoc, (m _).naturality u, h' i]
    simp
end

abbrev vertE (Z : C.Obj) : Strict (C ⇉ C) C := vert (K := C.bar) C Z

def recessTariff (L : C ⟶ D) (hm : Mark.Law m) (e : E) : Tariff (C ⇉ C) :=
  viaTariff (fun Z => (vertE Z).h ⋙ L.h)
    (fun Z => (vertE Z).exact.comp (DMap.exact L)) hm e

variable {L : C ⟶ D} {e : E} {a : Mark C}
  {A : Device (C ⇉ C)} {x y : A.Cell} {f : x.X ⟶ y.X}

lemma recessTariff_pays {hm : Mark.Law m} {k : ℕ} {W : Enh C C} :
    (recessTariff L hm e).pays k W ↔ ∀ Z, recess L m e k (W.ob Z) := Iff.rfl

omit [Stable C] [Stable D] [AddCommMonoid E] in
lemma Tack.backs (h : Tack a x y f) (ha : a.BacksMap (m e) L) (Z : C.Obj) :
    ∃ i : L.obj (y.X.ob Z) ≅ (m e).obj (L.obj (x.X.ob Z)),
      L.h.map (atV f Z) ≫ i.hom = (m e).arrow (L.obj (x.X.ob Z)) := by
  obtain ⟨j, hj⟩ := h.2 Z
  obtain ⟨i, hi⟩ := ha (x.X.ob Z)
  refine ⟨L.h.mapIso j ≪≫ i, ?_⟩
  change L.h.map (atV f Z) ≫ L.h.map j.hom ≫ i.hom = _
  rw [← Category.assoc, ← Functor.map_comp, hj]
  exact hi

lemma Tack.cost (h : Tack a x y f) (hm : Mark.Law m) (ha : a.BacksMap (m e) L) :
    (recessTariff L hm e).Cost 2 f := by
  intro W g t
  rw [recessTariff_pays]
  intro Z
  obtain ⟨i, hi⟩ := h.backs ha Z
  have t' : D.Tri ((m e).arrow (L.obj (x.X.ob Z))) (i.inv ≫ L.h.map (atV g Z)) := by
    have t₀ : D.Tri (L.h.map (atV f Z)) (L.h.map (atV g Z)) :=
      DMap.exact L ((vertE Z).exact t)
    exact D.triCat.of_iso' (.refl _) i (.refl _) t₀ (by simpa) (by simp)
  rw [recess, two_smul]
  exact hm.action.cone e t'

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
