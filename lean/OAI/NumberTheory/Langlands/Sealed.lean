module

public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Detecting cut-stable classes

A class of objects closed under stable operations and cutting is
determined by its intersection with any fixed heart. Includes
essential images of full displays.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

namespace Cuts

variable {C : TriCat} (P : Cuts C)

structure Sealed (R : C → Prop) : Prop extends C.Stable R where
  cut ⦃a X Y Z⦄ : P.IsCut a X Y Z → R Y → R X ∧ R Z

variable {P} {R S : C → Prop}

lemma Sealed.le (hr : P.Sealed R) (hs : C.Stable S)
    (p : ℝ) (h : ∀ ⦃X⦄, P.Ioc p (p+1) X → R X → S X) : R ≤ S := by
  refine P.heart_induction (R := fun X => R X → S X) p (fun X => h X.2) ?_ ?_
  · intro X Y s; rw [hr.susp s, hs.susp s]
  · intro a X Y Z t i j r
    obtain ⟨l, h⟩ := hr.cut t r
    exact hs.mid t.ext (i l) (j h)

lemma Sealed.eq (hr : P.Sealed R) (hs : P.Sealed S)
    (p : ℝ) (h : ∀ ⦃X⦄, P.Ioc p (p+1) X → (R X ↔ S X)) : R = S :=
  le_antisymm (hr.le hs.toStable p fun _ e => (h e).mp)
    (hs.le hr.toStable p fun _ e => (h e).mpr)

end Cuts

namespace TriCat

open scoped ZeroObject

lemma Exact.stable_ess {C D : TriCat} {F : C ⥤ D} (h : Exact F) [F.Full] :
    D.Stable F.essImage := by
  refine Stable.of_susp ?_ ?_ ?_
  · exact ⟨0, ⟨(h.isZero (isZero_zero C)).iso (isZero_zero D)⟩⟩
  · intro X Y s
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      obtain ⟨X', a⟩ := C.exists_loop Y
      exact ⟨X', ((a.map h).of_iso (.refl _) e).iso' s⟩
    · rintro ⟨X, ⟨e⟩⟩
      obtain ⟨Y', a⟩ := C.exists_susp X
      exact ⟨Y', ((a.map h).of_iso e (.refl _)).iso s⟩
  · rintro X Y Z t ⟨A, ⟨a⟩⟩ ⟨B, ⟨b⟩⟩
    obtain ⟨_, s⟩ := C.exists_loop B
    obtain ⟨f, g, u⟩ := (t.of_iso a.symm (.refl _) b.symm).rot' (s.map h)
    obtain ⟨l, hl⟩ := F.map_surjective f
    rw [← hl] at u
    obtain ⟨_, _, v⟩ := C.cone l
    exact ⟨_, ⟨((h v).cone_iso u).choose⟩⟩

end TriCat

lemma Price.Display.sealed_ess {C D : TriCat} {P : Price C} {Q : Price D} {F : C ⥤ D}
    (h : P.Display Q F) [F.Full] : Q.Sealed F.essImage where
  toStable := h.exact.stable_ess
  cut := by
    rintro p X Y Z t ⟨B, ⟨b⟩⟩
    have u := t.of_iso (.refl _) b.symm (.refl _)
    exact ⟨⟨_, ⟨(h.upper p B).some.symm ≪≫ u.upper.some⟩⟩,
      ⟨_, ⟨(h.lower p B).some.symm ≪≫ u.lower.some⟩⟩⟩


namespace Price

open scoped ZeroObject

variable {C : TriCat} {P : Price C}

/-- A cost compatible with stable operations and cutting. -/
structure Fee (P : Price C) (φ : C → ℝ) : Prop where
  zero : φ 0 = 0
  susp ⦃X Y⦄ : C.susp X Y → φ Y = φ X
  ext ⦃X Y Z⦄ : C.ext X Y Z → φ Y ≤ φ X + φ Z
  cut ⦃p X Y Z⦄ : P.IsCut p X Y Z → φ X ≤ φ Y ∧ φ Z ≤ φ Y

namespace Fee

variable {φ : C → ℝ} {X Y : C} (h : P.Fee φ)

include h

lemma iso (e : X ≅ Y) : φ X = φ Y := by
  obtain ⟨_, s⟩ := C.exists_susp X
  rw [← h.susp s, h.susp (s.of_iso e (.refl _))]

lemma nonneg (X) : 0 ≤ φ X := by
  obtain ⟨_, s⟩ := C.exists_susp X
  have l := h.ext s.ext
  rw [h.zero, h.susp s] at l
  linarith

lemma upper (X) (p : ℝ) : φ (P.upper p X) ≤ φ X := (h.cut (P.cut p X)).1
lemma lower (X) (p : ℝ) : φ (P.lower p X) ≤ φ X := (h.cut (P.cut p X)).2
lemma piece (X) (p q : ℝ) : φ (P.piece p q X) ≤ φ X := (h.lower _ q).trans (h.upper X p)

end Fee

lemma sealed_control {ι : Sort*} {φ : ι → C → ℝ}
    (h : ∀ i, P.Fee (φ i)) (w : ι → ℝ) :
    P.Sealed (fun X => ∃ c, ∀ i, φ i X ≤ c * w i) where
  toStable := by
    refine TriCat.Stable.of_susp ⟨0, fun i => by rw [(h i).zero, zero_mul]⟩ ?_ ?_
    · intro X Y s; simp_rw [fun i => (h i).susp s]
    · rintro X Y Z t ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, fun i => by rw [add_mul]; exact ((h i).ext t).trans (add_le_add (ha i) (hb i))⟩
  cut := by
    rintro p X Y Z t ⟨c, hc⟩
    exact ⟨⟨c, fun i => ((h i).cut t).1.trans (hc i)⟩, ⟨c, fun i => ((h i).cut t).2.trans (hc i)⟩⟩

end Price
end OAI.NumberTheory.Langlands
