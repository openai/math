module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hop
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Triangular costs in a square and between truncations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG

variable {C : TriCat.{0}} {A A' Y Y' : C}
variable {a : A ⟶ Y} {b : A' ⟶ Y'} {f : A ⟶ A'} {g : Y ⟶ Y'}

/-- Across a falling threshold over an isomorphism, the upper step
cost is exactly the intervening piece. -/
lemma leg_cost {P : Price C} {p q : ℝ} (h : Leg P.toCuts p a) (h' : Leg P.toCuts q b)
    (l : q ≤ p) [IsIso g] (sq : f ≫ b = a ≫ g) :
    P.cost f = P.mass (P.piece q p Y') := by
  obtain ⟨Z,r,s⟩ := C.cone a
  obtain ⟨W,_,t⟩ := C.cone f
  obtain ⟨_,_,t'⟩ := C.cone b
  have u : C.tri (f ≫ b) (inv g ≫ r) :=
    s.of_iso (Iso.refl _) (asIso g) (Iso.refl _) (by simp [sq]) (by simp)
  have c : P.IsCut p A A' W :=
    ⟨h.high,P.low_left (t.oct_ext t' u) (h.low s) (h'.low t') (by linarith), t.ext⟩
  have e := (((P.cut q Y').iso ⟨h'.high,h'.low t',t'.ext⟩).1).some
  exact (P.cost_eq t).trans (P.mass_iso ((c.iso
    ((P.cut_upper l Y').of_iso (Iso.refl _) e (Iso.refl _))).2.some))

lemma cross (sq : f ≫ b = a ≫ g) :
    ∃ j : C.coneObj a ⟶ C.coneObj b,
      ∀ {T : TriCat.{0}} (Q : Price T) (p : ℝ) {G : C ⥤ T} (_ : TriCat.Exact G),
        Q.rcost p (G.map j) ≤ Q.rcost p (G.map g) + Q.rcost (p-1) (G.map f) := by
  obtain ⟨i,_,s⟩ := C.coneObj_oct a g
  have e := C.coneObj_oct f b
  rw [sq] at e
  obtain ⟨_,j,t⟩ := e
  refine ⟨i ≫ j, fun Q p G h => ?_⟩
  rw [Functor.map_comp]
  refine (Q.rcost_comp_le ..).trans_eq ?_
  rw [Q.rcost_eq p (h s), Q.rcost_eq' p (h t)]
  exact congrArg₂ (· + ·) (Q.r_iso p (h.coneObj g).some.symm)
    (Q.r_iso _ (h.coneObj f).some.symm)

-- Use after G into a year/evaluation.
lemma eval_rcost {T : TriCat.{0}} (Q : Price T) (p : ℝ) {G : C ⥤ T} (h : TriCat.Exact G)
    (a : A ⟶ Y) :
    Q.rcost p (G.map a) = Q.r p (G.obj (C.coneObj a)) := Q.r_iso p (h.coneObj a).some

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
