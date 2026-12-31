module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareEcho
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RecordLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.ReplaySet.Airwaves
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Listening to bare emissions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable {L : Type} {W : UFrame L} {H H' : L → Type}
variable {Z : ∀ i, UFrame (H i)} {Z' : ∀ i, UFrame (H' i)}
variable {π : (W.bind Z).Reindex U} {π' : (W.bind Z').Reindex V}
variable {c : Seal.Mode}

lemma Years.Choir.inStock [DayLaw] [CastLaw] [CanvasLaw] (h : x.Choir π p s F m)
    (c : Seal.Mode) : (x.repeatBook π F m c).Stock (F.light s) :=
  ⟨h.ci,inferInstance,h.rows.mono fun _ t =>
    ⟨inferInstanceAs (Finite ↥F),t.bench c,(Route.enters_id _).toSafe,one_pos⟩⟩

set_option backward.isDefEq.lazyProjDelta false

private lemma feeds_again {j : ∀ i, (Z i).Branch (Z' i)}
    {l : ∀ i, Shift (x.pull (π.piece i)) (j i) (y.pull (π'.piece i))}
    (a : Recorded c π x F m) (d : Recorded c π' y F n)
    (good : (k.projector F m n).scope.Whole)
    {o : L → Prop} (ev : ∀ᶠ i in W.f, o i)
    (feed : ∀ i, o i → k.Feeds (π.piece i) (π'.piece i) (l i)) :
    Projector.ReplaySet (u := x.footage π F m) (v := y.footage π' F n)
      (k.projector F m n) (c := j)
      (fun i => (l i).projector F (m.pull (π.piece i)) (n.pull (π'.piece i))) o where
  good := ev
  left := a.valid
  right := d.valid
  base i g := funext (feed i g).bridges.base
  sale _ t := by
    filter_upwards [W.eventually_bind.mp (π.tendsto.eventually (t.freq good))] with i hi g
    exact (feed i g).reissue t hi

variable [DayLaw] [CastLaw] [CanvasLaw] [BookLaw] [Price.InitialAPI]

lemma Bell.listen (b : Bell K c) (r : RecordLaw K c) :
    (bareDepot K c).ScanLaw where
  scanRules := r.scanRules
  hear {I U S x p s} := {
    nested := r.nested
    air := by
      intro J V T y q _ k L W H H' Z Z' π π' j l F m n a t ci bij bij' pos v feed rows
      have h : x.Choir π p s F m := ⟨ci,bij,v.src,rows.mono fun _ e => e.src⟩
      have g : y.Choir π' q s F n := ⟨ci,bij',v.tgt,rows.mono fun _ e => e.tgt⟩
      obtain ⟨_,hw,lim⟩ := pos
      have u := feeds_again (l := l) (r.recorded h) (r.recorded g)
        v.plugged.whole (feed.and rows) (fun _ e => e.1)
      let D := bareDepot K c
      let R := fun i => (x.pull (π.piece i)).screen (Z i) F (m.pull (π.piece i))
      let S := fun i => (y.pull (π'.piece i)).screen (Z' i) F (n.pull (π'.piece i))
      exact u.comm
        (u := x.footage π F m) (v := y.footage π' F n)
        (R := R) (S := S)
        (X := x.screen U F m) (Y := y.screen V F n)
        (m := c) (f := D.emit k F m n)
        (a := D.scan x π F m) (b₀ := D.scan y π' F n)
        (r := a) (s := t)
        (t := fun i => D.emit (l i) F (m.pull (π.piece i)) (n.pull (π'.piece i)))
        (b.emits v) (fun _ e => b.emits e.2)
        (r.recorded h).sampled (r.recorded g).sampled
        lim hw (v.src.bench c) (v.tgt.bench c) (h.inStock c) (g.inStock c)
        v.src.ready (r.joint h v.ignited.wide) }

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
