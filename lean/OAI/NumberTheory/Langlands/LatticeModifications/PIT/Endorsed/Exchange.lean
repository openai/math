module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-!
# Endorsements survive changing the motion off a large set

The measures in the endorsement tests project year by year, so one can
use a packed change of both hop and operators. No need to normalize
radii or to prove uniqueness of the declared operator representation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Endorsed

open Supply Cube Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ}
variable {Y : Fin n → I → Tokens}

structure Pass (M : Machine I) (Y : Fin n → I → Tokens) (i : I) where
  hop : Hop M i n
  len : (j : Fin n) → (M.bench i).Arr hop.ped (M.V i (Y j i) ⊗ₒ hop.ped)

abbrev motion (f : ∀ i, Pass M Y i) : Motion M n := fun i => (f i).hop

abbrev ops (f : ∀ i, Pass M Y i) (j) : Op (Y j) (ped (motion f)) := fun i => (f i).len j

variable {f g : ∀ i, Pass M Y i} {s : Station I} {v : Viewer M}

lemma changes_executes (e : ∀ᶠ i in s.U.f, f i = g i)
    (h : Executes s (motion f) v (ops f)) :
    Executes s (motion g) v (ops g) := by
  filter_upwards [e,h] with i e h
  dsimp only [Op.asCar, Op.val, ops, ped, motion] at h ⊢
  rwa [← e]

variable [AddCommGroup D] {d : Duplex v.lamp D} {l : Heading D ι}
    {r : Range I} {w : Qty} {b : D}


lemma changes_runs (e : ∀ᶠ i in s.U.f, f i = g i)
    (h : RunsFee s r d l w b (ops f)) :
    RunsFee s r d l w b (ops g) where
  raises := h.raises
  pay z j c A m mk sc fits r t sr st := by
    refine Tendsto.congr' ?_ (h.pay z j c A m mk sc fits r t sr st)
    filter_upwards [e] with i e
    dsimp only [Op.spin, Op.act, Op.val, ops, ped, motion]
    rw [e]
  cube x a hlt A m mk sc fits r hr k := by
    refine Tendsto.congr' ?_ (h.cube x a hlt A m mk sc fits r hr k)
    filter_upwards [e] with i e
    dsimp only [toothSigned, Op.spin, Op.act, Op.val, ops, ped, motion]
    rw [e]


public lemma exchange {fee} {q q' : Motion M n}
    (h : Endorsed s r v d l fee q)
    (e : ∀ᶠ i in s.U.f, q' i = q i) :
    Endorsed s r v d l fee q' := by
  classical
  obtain ⟨Y,h,u,z,f,ex,runs⟩ := h
  have rad : Radii s q' fee Y := by
    refine { h with gain := ?_ }
    filter_upwards [e,h.gain] with i e
    rw [e]; exact id
  let p : ∀ i, Pass M Y i := fun i => ⟨q i, fun j => (f j).val i⟩
  let p' : ∀ i, Pass M Y i := fun i =>
    if q' i = q i then p i else ⟨q' i, fun _ => 0⟩
  have t : motion p' = q' := by
    funext i; by_cases eq : q' i = q i <;> simp [motion,p',eq,p]
  have a : ∀ᶠ i in s.U.f, p i = p' i := e.mono fun i e => (ite_eq_left e).symm
  refine ⟨Y,rad,u,z,?_⟩
  rw [← t]
  exact ⟨ops p',changes_executes a ex,changes_runs a runs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Endorsed
