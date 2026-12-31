module

public import OAI.NumberTheory.Langlands.Balanced
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Mixed tests through Serre meters at a common ultrafilter

Dual version on the opposite lattices.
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
  (R : ∀ i, RAM (Sb (X.rep i))ᵒᵈ (Sb (Y.rep i))ᵒᵈ (Sb (Z.rep i))ᵒᵈ)

def subDual (P : ULPlan U C) (X : P.cat) :
    BoundedLatticeHom (∀ i, (Sb (X.rep i))ᵒᵈ) (Sb X)ᵒᵈ where
  toFun a := P.sub X a
  map_sup' := P.sub_inf X
  map_inf' := P.sub_sup X
  map_top' := P.sub_bot X
  map_bot' := P.sub_top X

/-- Localization of mixed tests through Serre meters on the three legs. -/
def ultraDual : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ :=
  (pi R).map (subDual P X) (subDual Q Y) (subDual T Z)

theorem ultraDual_rel {a : ∀ i, Sb (X.rep i)} {b : ∀ i, Sb (Y.rep i)} {c : ∀ i, Sb (Z.rep i)}
    (h : ∀ i, (R i).rel (a i) (b i) (c i)) :
    (ultraDual X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) :=
  (pi R).map_rel _ _ _ h

theorem ultraDual_rel_ae {a : ∀ i, Sb (X.rep i)} {b : ∀ i, Sb (Y.rep i)}
    {c : ∀ i, Sb (Z.rep i)} (h : ∀ᶠ i in U.f, (R i).rel (a i) (b i) (c i)) :
    (ultraDual X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) := by
  classical
  let a' i := if (R i).rel (a i) (b i) (c i) then a i else ⊤
  have ha : P.sub X a' = P.sub X a :=
    P.sub_congr_ae X (h.mono fun _ h => ite_eq_left h)
  rw [← ha]
  apply ultraDual_rel
  intro i; unfold a'; split
  · assumption
  · exact (R i).bot_left _ _

/-- Localized rectangle test iff raw test after trimming the representatives
without changing any of the three limit cuts. -/
theorem ultraDual_rel_iff (a b c) :
    (ultraDual X Y Z R).rel (P.sub X a) (Q.sub Y b) (T.sub Z c) ↔
      ∃ a' b' c', a ≤ a' ∧ b ≤ b' ∧ c' ≤ c ∧ P.sub X a' = P.sub X a ∧
        Q.sub Y b' = Q.sub Y b ∧ T.sub Z c' = T.sub Z c ∧
        ∀ i, (R i).rel (a' i) (b' i) (c' i) :=
  (pi R).rel_map_iff _ _ _ _ _ _

theorem ultraDual_rel_lift {x y z} (h : (ultraDual X Y Z R).rel x y z) :
    ∃ a b c, P.sub X a = x ∧ Q.sub Y b = y ∧ T.sub Z c = z ∧
      ∀ i, (R i).rel (a i) (b i) (c i) := by
  obtain ⟨a, rfl⟩ := P.sub_surjective X x
  obtain ⟨b, rfl⟩ := Q.sub_surjective Y y
  obtain ⟨c, rfl⟩ := T.sub_surjective Z z
  obtain ⟨_, _, _, -, -, -, h'⟩ := (ultraDual_rel_iff ..).mp h
  exact ⟨_, _, _, h'⟩

theorem ultraDual_square (X X' : P.cat) (f : ∀ i, Mor (X'.rep i) (X.rep i)) :
    Square (subDual P X) (subDual P X') (fun a i => (f i).pull (a i)) (fun b i => (f i).push (b i))
      (P.map X' X f).pull (P.map X' X f).push where
  gc _ _ := forall_congr' fun i => ((f i).gc _ _).symm
  gc' := (Mor.gc _).dual
  lower := P.sub_pull X' X f
  upper := P.sub_push X' X f

variable (X' : P.cat) (Y' : Q.cat) (Z' : T.cat)
  (R' : ∀ i, RAM (Sb (X'.rep i))ᵒᵈ (Sb (Y'.rep i))ᵒᵈ (Sb (Z'.rep i))ᵒᵈ)

theorem ultraDual_compat (f : ∀ i, Mor (X'.rep i) (X.rep i)) (g : ∀ i, Mor (Y'.rep i) (Y.rep i))
    (h : ∀ i, Mor (Z'.rep i) (Z.rep i))
    (hc : ∀ i, (R i).Compat (R' i) (f i).pull (g i).pull (h i).push) :
    (ultraDual X Y Z R).Compat (ultraDual X' Y' Z' R')
      (P.map X' X f).pull (Q.map Y' Y g).pull (T.map Z' Z h).push :=
  (compat_pi hc).map (ultraDual_square ..) (ultraDual_square ..) (ultraDual_square ..)

theorem ultraDual_balanced (f : ∀ i, Mor (X.rep i) (X.rep i)) (g : ∀ i, Mor (Y.rep i) (Y.rep i))
    (h : ∀ i, Mor (Z.rep i) (Z.rep i))
    (hc : ∀ i, (R i).Balanced (f i).pull (g i).pull (h i).push) :
    (ultraDual X Y Z R).Balanced (P.map X X f).pull (Q.map Y Y g).pull (T.map Z Z h).push :=
  (balanced_pi hc).map (ultraDual_square ..) (ultraDual_square ..) (ultraDual_square ..)

end OAI.NumberTheory.Langlands.RAM
