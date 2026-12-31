module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Reflect

/-!
# Leg provenance: a port through the specified lens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Portico
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}
variable {L : Layer S} {H : Model L T} {V : Space R.k} {v : V ⟶ H.space}
  {n : ℕ} {D : Setting R}

abbrev Bows (S S' : Shape R) :=
  ∀ {A}, Badge S' A → Badge S A → Prop

def Meets (dot : Bows S S') {A} (i : Inspector S A) (j : Inspector S' A) : Prop :=
  (∃ b b', dot b' b ∧ i = b.inspector ∧ j = b'.inspector) ∨ Dark j

/-- Q realizes inside P, and along its special map every pair of full data
fitting through this lens, with compatible markings, reads the branch. -/
structure Helm (P : Arch M (.plain S' n) T' src) (Q : Portico H N v)
    (s : Shift H v M src)
    (dot : Bows S S') (p : Scan D L.reed) (q : Scan D O'.reed) : Prop where
  deep : O'.level ≤ n
  reflects : Q.Reflects (ebb _ P deep) s
  bows ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : H.port v (CommAlgCat.of R.k K)) (i j d) :
    Meets dot i j →
    H.special.map.app ((H.gate v).app u) = p.pick i d →
    faces P.recipient (P.sp.app (s.sp.app u)) j →
    Q.top.app u = q.pick j d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
