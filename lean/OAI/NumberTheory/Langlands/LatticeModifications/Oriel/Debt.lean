module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky

import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky.Liability
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Lifting one quotient

We isolate the corner-positive-lifting argument and its interface to
the bank: a subobject is affordable if any quotient realizing it as
corner kernel has relation arrows as required by positive lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory Flight Pair
open scoped Ac

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]

variable (s : Sky ι D E) (F : C ⥤ D)

/-- Relations for at least `k` units of the corner kernel. -/
def Backs (X : C) (K : Sb (s.val 0 (F.obj X))) (k : ℝ) : Prop :=
  s.Path F → s.Lit 0 (F.obj X) →
    ∀ (T : D), s.Lit 0 T → ∀ q : F.obj X ⟶ T,
      (s.map 0 q).ker = K →
      s.Relates F q (len E (s.val 0 (F.obj X)) - k)

abbrev Affordable (X : C) (K : Sb (s.val 0 (F.obj X))) :=
  Backs s F X K ((len E).sb K)

variable {s F} {X : C} {K : Sb (s.val 0 (F.obj X))}

theorem affordable
    (h : ∀ ε : ℝ, 0 < ε → ∃ k, (len E).sb K - ε ≤ k ∧ Backs s F X K k) :
    Affordable s F X K := by
  intro p x T t q e
  refine Sky.relates_of_add fun ε hε => ?_
  obtain ⟨_,c,b⟩ := h ε hε
  exact (b p x T t q e).mono (by linarith)


theorem lift_one (p : s.Path F)
    {Y T : D} {r : Y ⟶ F.obj X} {q : F.obj X ⟶ T} (tri : D.tri r q)
    {a : ι → ℚ} (l : Sky.Left a)
    (x : s.Lit a (F.obj X)) (y : s.Lit a Y) (t : s.Lit a T)
    (ok : Affordable s F X (s.map 0 r).range) :
    ∃ (Z : C) (i : F.obj Z ≅ T) (u : X ⟶ Z), F.map u ≫ i.hom = q := by
  have epi z (hz : a ≤ z) : (s.map z q).Epic :=
    (p.cohom z).epic' tri (y hz (by decide))
  suffices h : Draft.Emerges F (B := fun _ => X) (fun _ => q) by
    obtain ⟨_,_,_,e⟩ := h
    exact ⟨_,_,_,e 0⟩
  refine p.lift _ l ⟨fun _ => x, t, fun z hz => ?_⟩
    (fun _ => ⟨𝟙 _, by simp⟩) (fun _ => ?_)
  · change Filter.Tendsto (fun _ => len E (s.val z T) - (len E).rk (s.map z q)) _ _
    rw [(len E).rk_epic (epi z hz),sub_self]
    exact tendsto_const_nhds
  · have e := (ExactA.iff_range.mp ((p.cohom 0).pair tri)).symm
    refine (ok p (x.mono l.nonpos) _ (t.mono l.nonpos) _ e).mono ?_
    rw [← e]
    linarith only [(len E).ker_add_rk (s.map 0 q), (len E).rk_epic (epi _ l.nonpos)]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
