module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Team walks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Filter

namespace Team

variable {I : Type} {s : Station I} {n : ℕ} {Y : Fin n → I → Tokens} {w : Qty}

lemma walks (h : Team s w Y) (u : Mild s) : Walks s w Y where
  disj := h.disj
  each j := {
    width := h.width j
    allowed := h.allowed.mono (Eventually.of_forall (axis_within Y j))
    trim := u.lax _ _ (Eventually.of_forall (axis_within Y j)) h.trim
    plain := h.plain j }

lemma trim_empty (h : Team s w Y) (u : Mild s) :
    s.trim (fun _ => ∅) :=
  u.lax _ _ (Eventually.of_forall fun _ => Finset.empty_subset _) h.trim

lemma ofWalks (h : Walks s w Y) (j : JoinTrim s) (e : s.trim (fun _ => ∅)) :
    Team s w Y where
  allowed := (h.full j e).allowed
  trim := (h.full j e).trim
  disj := h.disj
  width i := (h.each i).width
  plain i := (h.each i).plain

end Team

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
