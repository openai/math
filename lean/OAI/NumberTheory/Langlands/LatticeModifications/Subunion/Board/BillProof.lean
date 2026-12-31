module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.BoardBill
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post.PostProof
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.Valid.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.Valid.Fit
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Cheap

/-!
# Paying the entire bill
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Peak

namespace Board
variable {α : Type} {a : Regalia α}
  {P : Desk} {J : Type} {b : Board a P J}
  {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
  {p : Invoice d} {q : Invoice e} {t : Finset J}

lemma Posted.good {l : (b.bill t).Entry p} {k : d.desk.Hom P}
    (h : b.Posted l k) : l.Good k where
  eligible := h.eligible
  sub := h.sub
  agree i hi := (h.holds i hi).agree

lemma Posted.fit {l : (b.bill t).Entry p} {k : d.desk.Hom P}
    (h : b.Posted l k) (v : b.Valid) {j} (w : b.Sees l j) : (b.post {j}).Fits := by
  obtain ⟨i,hi,mem⟩ := w
  exact v.fits_mono ((h.holds i hi).fits (k.sound (h.eligible i hi).sound))
    (Set.singleton_subset_iff.mpr mem)

/-- The bill of a paid board is valid as soon as the overlap
condition holds on the active singletons. -/
lemma Paid.bill_valid_of_fit {b : Board a d.desk J} {r y} {k : ℕ}
    (h : Paid d b t r y) (i : ∀ j ∈ t, (b.post {j}).Fits) (hg : a.Homog k) :
    Bill.Valid d (b.bill t) ⟨tag a k,r⟩ y := by
  have fit (s : Set J) (hs : s ⊆ t) : (b.post s).Fits :=
    h.valid.fits_of_finite (t.finite_toSet.subset hs) fun j hj => i j (hs hj)
  constructor
  · intro s hs
    have c := h.valid.covers s
    have f := fit s hs
    exact f.holds.cheap d (f.sound c) c h.pos h.nn h.free (h.pay s hs) hg
  · intro s u sub disj
    exact h.valid.blend disj (fit _ sub).holds
      (fit _ (Set.union_subset_iff.mp sub).1).holds
      (fit _ (Set.union_subset_iff.mp sub).2).holds

/-- And it suffices that the marks from posted unary scripts cover all
active colors. -/
lemma Paid.bill_valid {ι : Type} {N : Lab ι} {u : Direction N}
    {b : Board a u.desk J} {r y} {j : ℕ} (h : Paid u b t r y)
    {l : (b.bill t).Entry p} {m : (b.bill t).Entry q}
    {k : d.desk.Hom u.desk} {k' : e.desk.Hom u.desk}
    (hp : b.Posted l k) (hq : b.Posted m k')
    (cover : ∀ j ∈ t, b.Sees l j ∨ b.Sees m j) (hg : a.Homog j) :
    Bill.Valid u (b.bill t) ⟨tag a j,r⟩ y :=
  h.bill_valid_of_fit (fun j hj => (cover j hj).elim (hp.fit h.valid) (hq.fit h.valid)) hg

end Board
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
