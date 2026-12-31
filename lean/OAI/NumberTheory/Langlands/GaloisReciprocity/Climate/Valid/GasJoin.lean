module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Selector

/-!
# Fresh factor identities

When adjoining passive states, pairings against adjoined data suffer no
centering terms if passive pairings use centered flags. The other (active)
flags need not be centered at all.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid

open EN Physics

variable {S : Static} {C : Climate S} (h : C.Valid) (W : Type)
variable (X : Screen S) {A B D : Alphabet}
include h

lemma pair_adjoin_gas (y y' : X.Flag A) (x z : State C.G B) :
    (X.adjoin y (gas W C x)).pair (X.adjoin y' (gas W C z)) =
      y.pair y' + X.rank * (gas W C x).pair (gas W C z) := by
  simp [X.pair_adjoin, h.gas_eq, h.mean_embed]

lemma pair_adjoin_gas_left (y y' : X.Flag A) (x : State C.G B) :
    (X.adjoin y (gas W C x)).pair (X.run (.left A B) y') = y.pair y' := by
  simpa [h.gas_zero] using h.pair_adjoin_gas W X y y' x 0

lemma pair_adjoin_gas_right (y : X.Flag A) (x z : State C.G B) :
    (X.adjoin y (gas W C x)).pair (X.run (.right A B) (X.play (gas W C z))) =
      X.rank * (gas W C x).pair (gas W C z) := by
  simpa using h.pair_adjoin_gas W X y 0 x z

variable (y : X.Flag A) {x : State C.G B} {z : State C.G D}
  {p : Port B D} (split : SplitOff p x z)
include split

lemma factor_adjoin_gas :
    ∃ (T : Alphabet) (t : State C.G T) (q : Port ((A.prod B).prod T) (A.prod D)),
      plug A p = (Port.left (A.prod B) T).trans q ∧
      X.adjoin y (gas W C z) = X.run q (X.adjoin (X.adjoin y (gas W C x)) (gas W C t)) := by
  obtain ⟨T, t, g, rfl, rfl⟩ := split
  refine ⟨T, t, (Lab.Gate.assoc A B T).port.trans (plug A g.port), rfl, ?_⟩
  rw [Rack.run_trans, h.gas_push, h.gas_tens, X.assoc_adjoin, plug,
    X.run_prod_adjoin, Rack.run_refl]

lemma pair_adjoin_gas_split (F : X.Flag (A.prod B)) :
    (X.adjoin y (gas W C z)).pair (X.run (plug A p) F) =
      (X.adjoin y (gas W C x)).pair F := by
  obtain ⟨T, t, q, pq, fact⟩ := h.factor_adjoin_gas W X y split
  rw [fact, pq, Rack.run_trans, Rack.pair_run, h.pair_adjoin_gas_left]

lemma pair_play_split (F : S.Flag (A.prod B)) :
    (X.adjoin y (gas W C z)).pair (X.play (S.run (plug A p) F)) =
      (X.adjoin y (gas W C x)).pair (X.play F) := by
  rw [Screen.play_run, h.pair_adjoin_gas_split W X y split]

lemma dist_adjoin_gas_split (F G : X.Flag (A.prod B)) :
    dist (X.adjoin y (gas W C z) + X.run (plug A p) F)
        (X.adjoin y (gas W C z) + X.run (plug A p) G) =
      dist (X.adjoin y (gas W C x) + F) (X.adjoin y (gas W C x) + G) := by
  obtain ⟨T, t, q, pq, fact⟩ := h.factor_adjoin_gas W X y split
  rw [fact, pq, Rack.run_trans, Rack.run_trans, ← Rack.run_add, ← Rack.run_add,
    Rack.dist_run, ← Screen.adjoin_add_left, ← Screen.adjoin_add_left, Screen.dist_adjoin_left]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
