module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Team

/-!
# Team descent criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  {L M N : s.Lat} {I : Type}
  {Z : I → Space k} {J : ∀ i, GD (Z i)} {f : ∀ i, Z i ⟶ X}

variable (p) in
structure Ballot (u : ∀ i, (J i).Map G (f i)) : Prop where
  bij : Function.Bijective (rollE u)
  detect : ∀ {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
    {g : Y ⟶ X} (v : H.Map G g) {c d : EPic H},
    (∀ (i) {T : Space k} {K : GD T} [PerfectLocal p T] [PerfectLocal p K.arr]
      {l : T ⟶ Y} {r : T ⟶ Z i} (a : K.Map H l) (b : K.Map (J i) r),
      l ≫ g = r ≫ f i → a.arr ≫ v.arr = b.arr ≫ (u i).arr →
      EPic.pull a c = EPic.pull a d) → c = d

lemma good_swap {g g' : Y ⟶ X} {v : H.Map G g} {v' : H.Map G g'}
    (e : g = g') (e' : v.arr = v'.arr)
    {c : EPic G} (h : Good (L.pull v') (M.pull v') (EPic.pull v' c)) :
    Good (L.pull v) (M.pull v) (EPic.pull v c) := by
  subst g'
  obtain rfl : v = v' := by cases v; cases v'; cases e'; rfl
  exact h

lemma Ballot.team [Finite I] {u : ∀ i, (J i).Map G (f i)} (B : Ballot p u)
    (t : ∀ i, Team (L.pull (u i)) (M.pull (u i))) : Team L M := by
  constructor
  · choose c hc using fun i => (t i).coin
    obtain ⟨a,ha⟩ := B.bij.2 c
    have ac (i) : EPic.pull (u i) a = c i := congrFun ha i
    refine ⟨a,?_⟩
    intro Y H _ _ _ v d w
    apply B.detect v
    intro i T K _ _ _ _ l r e e'
    rw [← EPic.pull_comp]
    have h : Good (L.pull (l.trans v)) (M.pull (l.trans v)) (EPic.pull (l.trans v) a) := by
      apply good_swap (v' := r.trans (u i)) e e'
      rw [EPic.pull_comp,ac]
      exact (hc i).pull r
    exact h.at_wage (w.pull l)
  · intro a b h
    apply B.bij.1
    funext i
    change EPic.pull (u i) a = EPic.pull (u i) b
    apply (t i).solves
    intro T K _ _ _ v d w
    rw [← EPic.pull_comp,← EPic.pull_comp]
    exact h _ w
  · intro a b h
    apply roll_injective u B.bij.1
    funext i
    change EPic.pullQ (u i) a = EPic.pullQ (u i) b
    apply (t i).solvesQ
    intro T K _ _ _ v d w
    rw [← EPic.pullQ_comp,← EPic.pullQ_comp]
    exact h _ w

lemma team_one {g : Y ⟶ X} (u : H.Map G g)
    (bij : Function.Bijective (EPic.pull u))
    (detect : ∀ {X' : Space k} {G' : GD X'} [PerfectLocal p X'] [PerfectLocal p G'.arr]
      {f : X' ⟶ X} (v : G'.Map G f) {c d : EPic G'},
      (∀ {T : Space k} {K : GD T} [PerfectLocal p T] [PerfectLocal p K.arr]
        {l : T ⟶ X'} {r : T ⟶ Y} (a : K.Map G' l) (b : K.Map H r),
        l ≫ f = r ≫ g → a.arr ≫ v.arr = b.arr ≫ u.arr →
        EPic.pull a c = EPic.pull a d) → c = d)
    (t : Team (L.pull u) (M.pull u)) : Team L M := by
  have B : Ballot p (fun _ : Unit => u) := by
    refine ⟨⟨fun _ _ e => bij.1 (congrFun e ()),?_⟩,?_⟩
    · intro b
      obtain ⟨a,e⟩ := bij.2 (b ())
      exact ⟨a,funext (fun _ => e)⟩
    · intro _ _ _ _ _ v _ _ h
      exact detect v (h ())
  exact B.team (fun _ => t)

omit [ZeroCast k p] [PerfectRing k p] in
lemma pullQ_inj {g : Y ⟶ X} (u : H.Map G g)
    (inj : Function.Injective (EPic.pull u)) :
    Function.Injective (EPic.pullQ u) :=
  fun _ _ e => roll_injective (fun _ : Unit => u) (fun _ _ h => inj (congrFun h ()))
    (funext fun _ => e)

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
