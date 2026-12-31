module

import OAI.NumberTheory.Langlands.BookUtil
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Album
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.ClipSpread

/-! # Spread scan -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT DG _root_.CategoryTheory _root_.Filter Supply Lab

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I L : Type} {U : UFrame I} {W : UFrame L}
  {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {S : Theme I} {x : Years K S}
  {π : (W.bind Z).Reindex U}
  {p : x.Buttons} {s : ℕ → ℕ} {F G : Face} {m n : S.Records}
  {c : Seal.Mode}

namespace Years.Choir

variable [AlbumLaw] [SealLaw] [BookLaw] [Price.InitialAPI]

theorem spread {L' : Type} {W' : UFrame L'} {H' : L' → Type} {Z' : ∀ i, UFrame (H' i)}
    {r : W'.Reindex W} {f : ∀ i, (Z' i).Reindex (Z (r i))} (c) :
    let e := π.comp (r.spreads f)
    x.Choir π p s F m →
    (x.pull e).Choir (W := W') (Z := Z') (.id _) (p.pull e) s F (m.pull e) →
    x.scan π F m c ≫
      (x.repeatBook π F m c).bup.send (x.repeatBook e F m c).bup r
        (fun i => (bareDepot K c).echo (x.pull (π.piece (r i))) (f i) F
          (m.pull (π.piece (r i)))) =
      (bareDepot K c).echo x e F m ≫ (x.pull e).scan (W := W') (Z := Z') (.id _) F (m.pull e) c := by
  intro e h k
  let B := x.repeatBook π F m c
  let C := x.repeatBook e F m c
  let g : ∀ i, B.C (r i) ⟶ C.C i := fun i =>
    (bareDepot K c).echo (x.pull (π.piece (r i))) (f i) F (m.pull (π.piece (r i)))
  have a := AlbumLaw.archive c h
  have b := AlbumLaw.archive c k
  have boot : x.Again e p s F m := ⟨h.full,k.full⟩
  have i := AlbumLaw.echo c boot
  have row : ∀ᶠ j in W'.f, (x.pull (π.piece (r j))).Again (f j)
      (p.pull (π.piece (r j))) s F (m.pull (π.piece (r j))) :=
    ((r.tendsto.eventually h.rows).and k.rows).mono fun _ v => ⟨v.1,v.2⟩
  have pf : ∀ᶠ j in W'.f, (B.A (r j)).Passport (C.A j) (.id ↥F) 1 (g j) :=
    row.mono fun _ v => (AlbumLaw.echo c v).toPassport
  have win := Window.id W' C.A
  have rate : Tendsto (fun _ => (1 : ℝ)) W'.f (nhds 1) := tendsto_const_nhds
  have cheap : Catalog.CheapVia r B.A C.A g :=
    let u := win.cheap (a.inStock.reindex r) b.inStock rate pf
    ⟨⟨_,a.inStock⟩,⟨_,b.inStock⟩,u.bound⟩
  have ok := AlbumLaw.ready c h.full
  have valid : C.bup.Valid := b.inStock.inPrint.valid
  refine a.dense.sample_unique_route ok.1 ok.2 b.inStock
    (win.admits i.safe b.inStock)
    (a.samples.spread valid (a.valid.total_reindex r _) cheap.via) ?_
    (a.passport.comp (cheap.manifest rate one_pos pf))
    (i.toPassport.comp b.passport)
  let d := (x.pull e).clips (W := W') (Z := Z') (.id _) F (m.pull e)
  have l : Clippings.Spread (f := fun i => f i) (x.clips π F m) r d :=
    ⟨x.reprise e F m, .of_forall fun j =>
      (x.pull (π.piece (r j))).reprise (f j) F (m.pull (π.piece (r j)))⟩
  let z := fun j => (x.clipRows π F m c (r j)).post (g j).h
  have lift := l.samples a.valid b.valid valid b.samples (z := z)
    (row.mono fun _ v _ => (AlbumLaw.echo c v).gen)
  exact lift.comp ⟨Graph.Rep.isoPre i.gen.some ((x.clips π F m).forget _)⟩

end Years.Choir
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
