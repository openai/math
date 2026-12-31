module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Lifted

/-! Seat action through all bonuses. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open PIT Emission Supply Filter Bonus
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma square {C : Ac.{0}} (F : AF C C)
    {X Y Z X' Y' Z' : C}
    (x : IsoA (F X) X') (y : IsoA (F Y) Y') (z : IsoA (F Z) Z')
    {f : Mor X Y} {d : Mor Y Z} {n : Mor X Z}
    {f' : Mor X' Y'} {d' : Mor Y' Z'} {n' : Mor X' Z'}
    (iso : d.IsIso) (e : f ≫ₐ d = n) (e' : f' ≫ₐ d' = n')
    (hd : F.map d ≫ₐ z.hom = y.hom ≫ₐ d')
    (hn : F.map n ≫ₐ z.hom = x.hom ≫ₐ n') :
    F.map f ≫ₐ y.hom = x.hom ≫ₐ f' := by
  have h : d'.IsIso := by
    refine Mor.IsIso.of_seq_right ?_ y.hom_isIso
    rw [← hd]
    exact (F.map_isIso iso).seq z.hom_isIso
  apply h.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,← hd,← Mor.seq_assoc,← AF.map_seq,e,e',hn]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  [Serre.Available.{0}] (P : Port K T) (m : Seal.Mode)

variable {P m} {A : Ac.{0}} [Tensor A] {q : (book P).Prompt P.F.cone m A}
  {s : ActionA (house P m) A} {c : q.Cue s} {t : c.Plays}

abbrev stub (c : q.Cue s) (x : P.V) (a : (book P).thread) :
    IsoA (s (page P m x) (q.c.via a)) (page P m (put P x a)) :=
  c.sit (P.key x) a

lemma forOld (l : Ticket t) {x y} (d : P.Old x y) (a) :
    (s.right (q.c.via a)).map (here P m d) ≫ₐ (stub c y a).hom =
      (stub c x a).hom ≫ₐ here P m (putOld P d a) :=
  l.edge (x := P.key x) (y := P.key y) (P.horizon d) a

/-- Acting on any bonus denotation agrees with literal installation
through the seats of the Cue. -/
theorem endorse {pay : Payment P m} (legal : Legal P m pay) (l : Ticket t)
    {x y} (f : P.Edge x y) (a) :
    s.map (pay f) (aid (q.c.via a)) ≫ₐ (stub c y a).hom =
      (stub c x a).hom ≫ₐ pay (putEdge P f a) := by
  obtain ⟨z,d,n,iso,e⟩ := legal.denom f
  exact square (s.right (q.c.via a)) (stub c x a) (stub c y a) (stub c z a)
    iso (legal.post f d n e)
    (legal.post _ _ _ (put_seq P f d n e a))
    (forOld l d a) (forOld l n a)

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
