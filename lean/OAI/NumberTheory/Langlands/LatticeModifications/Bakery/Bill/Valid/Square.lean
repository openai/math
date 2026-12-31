module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Today

/-!
# Apart squares via a flat tile
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

open Cube Wall Filter Orchard.Prices

namespace Bill.Valid

variable {R : Roster} {S : Wall.Shape R} {τ : Type}
    [Finite τ] {Q : Counter S τ} {v : Viewer M}
    {q : Annual s v.lamp O H} {r : Recipe q D}
    {h : Heading D ι} {c : Bill r Q}
    (b : c.Valid h) (g : r.Valid h)
include b

lemma label_square (u a d w) :
    apartLabel Q (c.label (u,a)) d w =
      c.label (u,a+wane (fun i => c.debit (d i)) w) := by
  rw [apartLabel, wane, ← Finset.sum_neg_distrib]
  have t (i) : (if w i then Orchard.Prices.relief Q (d i) else 0) =
      c.label (0, -(if w i then c.debit (d i) else 0)) := by
    split
    · exact (b.relief _).symm
    · rw [neg_zero]
      exact (map_zero _).symm
  simp_rw [t]
  rw [← map_sum, ← map_add]
  congr 1
  ext <;> simp
  exact add_comm _ _

include g

lemma aperture_square (a) (d : Fin 2 → Q.E) (w) :
    r.aperture (a + wane (fun i => c.debit (d i)) w) = r.aperture a := by
  rw [map_add, wane, map_neg, map_sum]
  rw [Finset.sum_eq_zero, neg_zero, add_zero]
  intro i _
  split
  · exact (g.relief (b.eff _)).1
  · exact map_zero _

lemma separates [WageKit] (rdy : q.Ready)
    {d : Fin 2 → Q.E} (sides : Q.desk.apart (d 0) (d 1)) (scopeY) :
    r.office.Separates s scopeY h (fun i => c.debit (d i)) := by
  refine ⟨fun _ => b.eff _, ?_⟩
  intro x a live A m hm _ k
  let u := s.temper (fun i => (A i).width)
  let T := c.price.apart q.W (c.label (u,a)) d
  have flat : T.Pairable := b.tiler.apart_pairable rdy.window sides (by
    intro w
    rw [b.label_square]
    exact b.fits (live w) _ (Station.variety_near hm.width))
  have z (w) (_ : T.Has w) : T.z w = q.z (r.aperture a) A := by
    change c.price.width (apartLabel Q _ d w) = _
    rw [b.label_square,b.width, Recipe.z, b.aperture_square g]
    rfl
  have post : q.Post (r.aperture a) A m := by
    rw [← b.aperture_square g a d ⊥]
    exact g.post (g.live (live _)).1 hm
  have fee (w) : T.a w = r.fee (a + wane (fun i => c.debit (d i)) w) := by
    change c.price.fee (apartLabel Q _ d w) = _
    rw [b.label_square,b.fee]
  have small := (WageKit.ledger rdy).flat O.native T flat (fun _ => rfl)
    _ _ _ post z k (Nat.zero_le _)
  apply (WageKit.ledger rdy).small
  simpa only [Annual.high,Annual.low,fee,Recipe.office, Duplex.hi, Duplex.lo,
    Recipe.duo, b.aperture_square g] using! small

end Bill.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
