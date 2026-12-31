module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.State
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Moving a vault along a gloved transfer -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

open Limits
open scoped ZeroObject

section

variable {C D : TriCat.{0}} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {P Q R : C → Prop}

lemma Remainder.id (X : C) (z : P 0) : Remainder (𝟙 X) P :=
  ⟨_, _, C.id₁ X, z⟩

lemma Remainder.mono (h : Remainder f P) (le : ∀ Z, P Z → Q Z) : Remainder f Q :=
  let ⟨_,_,t,p⟩ := h
  ⟨_,_,t,le _ p⟩

lemma Remainder.comp (h : Remainder f P) (k : Remainder g Q)
    (r : ∀ {A B C' : C}, C.ext A B C' → P A → Q C' → R B) : Remainder (f ≫ g) R := by
  obtain ⟨_,_,t,p⟩ := h
  obtain ⟨_,_,u,q⟩ := k
  obtain ⟨_,_,v⟩ := C.cone (f ≫ g)
  exact ⟨_,_,v,r (t.oct_ext u v) p q⟩

lemma Remainder.map {F : C ⥤ D} {S : D → Prop} (h : Remainder f P)
    (ex : TriCat.Exact F) (le : ∀ Z, P Z → S (F.obj Z)) : Remainder (F.map f) S :=
  let ⟨_,_,t,p⟩ := h
  ⟨_,_,ex t,le _ p⟩

end

variable {ε μ ε' μ' δ : ℝ} {R : Route} {i j : ℕ}

lemma turn_le (G : Grid) : turn G ≤ dawn G :=
  Nat.le_add_right _ _

lemma Glove.low {F : (R.X i).Act ⥤ (R.X j).Act}
    (g : Glove R.G (R.carry i) (R.carry j) F δ)
    {p p' : ℝ} {X : (R.X i).Act} (h : (R.Q i).Low p X) (l : p + δ ≤ p') :
    (R.Q j).Low p' (F.obj X) :=
  (R.Q j).low_mono ((g.phase 0 (Nat.zero_le _)).low h) l

lemma Glove.mass_le {F : (R.X i).Act ⥤ (R.X j).Act}
    (g : Glove R.G (R.carry i) (R.carry j) F δ) (d : δ ≤ 1)
    {k : ℕ} (hk : k ≤ dawn R.G) {X : (R.X i).Act}
    (h : ((R.X i).P (R.G.gap k)).mass X ≤ μ) :
    ((R.X j).P (R.G.gap k)).mass (F.obj X) ≤ 2 * μ :=
  (g.mass _ hk X).trans
    (mul_le_mul (by linarith) h (Price.mass_nonneg ..) (by norm_num))

variable {F : (R.X i).Act ⥤ (R.X j).Act}

@[expose] def moved (F : (R.X i).Act ⥤ (R.X j).Act) (B : Store R i) : Store R j :=
  (F.obj '' B.1, F.obj '' B.2)

lemma Shelf.move {n B} (s : Shelf R i n ε B)
    (g : Glove R.G (R.carry i) (R.carry j) F δ)
    (l : ε + δ ≤ ε') (hn : n ≤ dawn R.G) : Shelf R j n ε' (F.obj '' B) where
  carry := g.carry _ s.carry
  phase k h := by
    rintro _ ⟨X,x,rfl⟩
    obtain ⟨a,b⟩ := s.phase k h X x
    have u := g.phase k (h.trans hn)
    have w : wid ε + δ ≤ wid ε' := by unfold wid; linarith
    exact ⟨fun _ p => u.ge a (by linarith), Cuts.low_mono _ (u.low b) w⟩

lemma Mist.move {k X} (m : Mist ((R.X i).P (R.G.gap k)) ε μ X)
    (ex : TriCat.Exact F) (g : Glove R.G (R.carry i) (R.carry j) F δ)
    (d : δ ≤ 1) (l : ε + δ ≤ ε') (h : 2*μ ≤ μ') (hk : k ≤ dawn R.G) :
    Mist ((R.X j).P (R.G.gap k)) ε' μ' (F.obj X) := by
  obtain ⟨_,_,t,a,b⟩ := m
  have w : wid ε + δ ≤ wid ε' := by unfold wid; linarith
  exact ⟨_,_, t.map ex, fun _ p => (g.phase k hk).ge a (by linarith),
    (g.mass_le d hk b).trans h⟩

lemma Entry.move {B X M} {v : X ⟶ M} (e : Entry R i ε μ B v)
    (ex : TriCat.Exact F) (g : Glove R.G (R.carry i) (R.carry j) F δ)
    (d : δ ≤ 1) (l : ε + δ ≤ ε') (h : 2*μ ≤ μ') :
    Entry R j ε' μ' (moved F B) (F.map v) where
  mono := e.mono.map ex fun _ a => g.low a (by linarith)
  vault := by
    refine ⟨e.vault.shelf₁.move g l (turn_le _), e.vault.shelf₂.move g l (turn_le _), ?_⟩
    obtain ⟨_,a,_,b,_,_,t,u,m,n⟩ := e.vault.holds
    exact ⟨_, ⟨_,a,rfl⟩, _, ⟨_,b,rfl⟩, _,_, t.map ex, u.map ex,
      Mist.move (k := 0) m ex g d l h (Nat.zero_le _), n.move ex g d l h (turn_le _)⟩

lemma Entry.pre {B X M} {v : X ⟶ M} (e : Entry R i ε μ B v)
    {Y} {f : Y ⟶ X} (a : Remainder f ((R.Q i).Low (R.base + 1 + ε))) :
    Entry R i ε μ B (f ≫ v) :=
  ⟨e.vault, a.comp e.mono fun t x y => (R.Q i).low_ext t x y⟩

lemma compare_id {X M} (x : Parcel R i X) (v : X ⟶ M) (h : 0 ≤ μ) :
    Compare x (𝟙 X) v μ :=
  fun a _ => ⟨_, x.p.sign a ≫ v, 𝟙 _, by simp, Remainder.id M
    (((R.Q i).mass_zero).le.trans h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
