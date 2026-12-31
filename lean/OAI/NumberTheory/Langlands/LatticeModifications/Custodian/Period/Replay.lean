module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Telescope

/-!
# Repricing panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Lander
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I σ : Type} {M : Machine I} {p p' : Lamps M}
    {s : Station I} {h : Holders p} {h' : Holders p'} {O : Orchard σ}
    {q : Period s h O}
    {k : q.Mount h'}

def castPanel (q : Period s h O) (h' : Holders p') (a : O.Fee) : h'.Panel :=
  fun i A => copyCut (lock h i) (lock h' i) (q.panel a i A)

private lemma cast_sal {B : Bench} {k l : Locker B} (eq : k = l)
    {X : B.N} {u : k.c.Cut X} (sal : k.shelf.sal u) :
    l.shelf.sal (copyCut k l u) := by
  cases eq; rw [copyCut_self]; exact sal

lemma Paired.replay [PrintingKit] {x a} (e : q.Paired k) (g : q.Good)
    (g' : (q.mounted k).Good) (v : O.Valid a) :
    BiOrd s x (q.castPanel h' a).screen ((q.mounted k).annual.plate 0 a) := by
  have sal : (q.panel a).Sal s.U := q.booklet.pin_sal ..
  have paid : (q.castPanel h' a).Sal s.U := by
    filter_upwards [sal,e.locks] with i ok eq A using cast_sal eq (ok A)
  have w : h'.Valid s.U := g'.sleeve.mono fun _ t => t.valid
  have l := Holders.frames w paid
  have r := Holders.frames w (P := (q.mounted k).panel a) (k.booklet.pin_sal ..)
  exact ⟨fun A _ o => (l A).ble (r A)
      (g'.compare o v (e.inked (g.inked o v)) (g'.inked o v)),
    fun A _ o => (r A).ble (l A)
      (g'.compare o v (g'.inked o v) (e.inked (g.inked o v)))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
