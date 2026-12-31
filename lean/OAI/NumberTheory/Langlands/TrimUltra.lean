module

public import OAI.NumberTheory.Langlands.Balanced
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Mixed tests through Serre meters at a common ultrafilter

Raw coordinates can have unbounded lengths (and the limit as well).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.RAM

open Filter
open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C D E : I → Ac.{v}}
  [∀ i, Abel (C i)] [∀ i, Abel (D i)] [∀ i, Abel (E i)]
  {P : ULPlan U C} {Q : ULPlan U D} {T : ULPlan U E}
  [Serre.Available.{max u v}]
  (X : P.cat) (Y : Q.cat) (Z : T.cat)
  (R : ∀ i, RAM (Sb (X.rep i)) (Sb (Y.rep i)) (Sb (Z.rep i)))

/-- Localization of mixed tests through Serre meters on the three legs. -/
def ultra : RAM (Sb X) (Sb Y) (Sb Z) :=
  (pi R).map (P.subHom X) (Q.subHom Y) (T.subHom Z)

theorem ultra_rel {a : ∀ i, Sb (X.rep i)} {b : ∀ i, Sb (Y.rep i)} {c : ∀ i, Sb (Z.rep i)}
    (h : ∀ i, (R i).rel (a i) (b i) (c i)) :
    (ultra X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) :=
  (pi R).map_rel _ _ _ h

theorem ultra_rel_ae {a : ∀ i, Sb (X.rep i)} {b : ∀ i, Sb (Y.rep i)}
    {c : ∀ i, Sb (Z.rep i)} (h : ∀ᶠ i in U.f, (R i).rel (a i) (b i) (c i)) :
    (ultra X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) := by
  classical
  let a' i := if (R i).rel (a i) (b i) (c i) then a i else ⊥
  have ha : P.sub X a' = P.sub X a :=
    P.sub_congr_ae X (h.mono fun _ h => ite_eq_left h)
  rw [← ha]
  apply ultra_rel
  intro i; unfold a'; split
  · assumption
  · exact (R i).bot_left _ _

/-- Localized rectangle test iff raw test after trimming the representatives
without changing any of the three limit cuts. -/
theorem ultra_rel_iff (a b c) :
    (ultra X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) ↔
      ∃ a' b' c', a' ≤ a ∧ b' ≤ b ∧ c ≤ c' ∧ P.sub X a' = P.sub X a ∧
        Q.sub Y b' = Q.sub Y b ∧ T.sub Z c' = T.sub Z c ∧
        ∀ i, (R i).rel (a' i) (b' i) (c' i) :=
  (pi R).rel_map_iff _ _ _ _ _ _

theorem ultra_rel_lift {x y z} (h : (ultra X Y Z R).rel x y z) :
    ∃ a b c, P.sub X a = x ∧ Q.sub Y b = y ∧ T.sub Z c = z ∧
      ∀ i, (R i).rel (a i) (b i) (c i) := by
  obtain ⟨a, rfl⟩ := P.sub_surjective X x
  obtain ⟨b, rfl⟩ := Q.sub_surjective Y y
  obtain ⟨c, rfl⟩ := T.sub_surjective Z z
  obtain ⟨_, _, _, -, -, -, h'⟩ := (ultra_rel_iff ..).mp h
  exact ⟨_, _, _, h'⟩

theorem ultra_square (X X' : P.cat) (f : ∀ i, Mor (X.rep i) (X'.rep i)) :
    Square (P.subHom X) (P.subHom X') (fun a i => (f i).push (a i)) (fun b i => (f i).pull (b i))
      (P.map X X' f).push (P.map X X' f).pull where
  gc _ _ := forall_congr' fun i => (f i).gc _ _
  gc' := Mor.gc _
  lower := P.sub_push X X' f
  upper := P.sub_pull X X' f

variable (X' : P.cat) (Y' : Q.cat) (Z' : T.cat)
  (R' : ∀ i, RAM (Sb (X'.rep i)) (Sb (Y'.rep i)) (Sb (Z'.rep i)))

theorem ultra_compat (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i))
    (h : ∀ i, Mor (Z.rep i) (Z'.rep i))
    (hc : ∀ i, (R i).Compat (R' i) (f i).push (g i).push (h i).pull) :
    (ultra X Y Z R).Compat (ultra X' Y' Z' R')
      (P.map X X' f).push (Q.map Y Y' g).push (T.map Z Z' h).pull :=
  (compat_pi hc).map (ultra_square ..) (ultra_square ..) (ultra_square ..)

theorem ultra_balanced (f : ∀ i, Mor (X.rep i) (X.rep i)) (g : ∀ i, Mor (Y.rep i) (Y.rep i))
    (h : ∀ i, Mor (Z.rep i) (Z.rep i))
    (hc : ∀ i, (R i).Balanced (f i).push (g i).push (h i).pull) :
    (ultra X Y Z R).Balanced (P.map X X f).push (Q.map Y Y g).push (T.map Z Z h).pull :=
  (balanced_pi hc).map (ultra_square ..) (ultra_square ..) (ultra_square ..)

end OAI.NumberTheory.Langlands.RAM
