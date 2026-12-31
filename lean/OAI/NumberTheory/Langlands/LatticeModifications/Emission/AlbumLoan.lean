module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Wardrobe
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BookUtil

/-! # Loans across samples -/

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

namespace Wardrobe

variable {R : Wardrobe x} {q : R.out.Buttons} {t : ℕ → ℕ}

abbrev RowIncludes (R : Wardrobe x) (π : (W.bind Z).Reindex U)
    (F : Face) (m : S.Records) (G : Face) (n : S.Records) (i) :=
  (R.pull (π.piece i)).Includes (Z i) F (m.pull (π.piece i)) G (n.pull (π.piece i))

theorem samples [BookLaw] (a : Archive c π x s F m)
    (b : Archive c π R.out t G n)
    (j : R.Includes U F m G n) (w : ∀ᶠ i in W.f, R.RowIncludes π F m G n i)
    (u : (relief F.plainHead.eff).Map (relief G.plainHead.eff))
    {z : ∀ i, (((x.clips π F m).row i).grove.seeds F.plainHead.eff).Rep
      ((R.out.repeatBook π G n c).C i).Obj}
    (e : ∀ᶠ i in W.f, ∀ h : R.RowIncludes π F m G n i,
      Nonempty (z i ≅ (R.out.clipRows π G n c i).pre (h.graph.box u))) :
    (x.clips π F m).Samples (R.out.repeatBook π G n c)
      (((R.out.scene U G n).gen c).pre (j.graph.box u)) z (R.out.scan π G n c) :=
  Clippings.Loan.samples (M := x.machine m) (c := x.clips π F m)
    (R := (x.machine n).R) ⟨j,w⟩ a.valid b.valid b.inStock.inPrint.valid u b.samples e

variable [AlbumLaw] [SealLaw] [BookLaw] [Price.InitialAPI]

theorem Loan.scan
    {a : ℝ} {f} (j : R.Loan U c F m G n a f)
    (h : x.Choir π p s F m) (k : R.out.Choir π q t G n)
    {r} (pos : PosRate W r)
    {g : ∀ i, (x.repeatBook π F m c).C i ⟶ (R.out.repeatBook π G n c).C i}
    (w : ∀ᶠ i in W.f, (R.pull (π.piece i)).Loan (Z i) c F (m.pull (π.piece i))
      G (n.pull (π.piece i)) (r i) (g i))
    (v : Window W (R.out.repeatBook π G n c).A (orth F) (F.route G)) :
    CommSq f (x.scan π F m c) (R.out.scan π G n c)
      ((x.repeatBook π F m c).bup.send (R.out.repeatBook π G n c).bup id g) := by
  let z := fun i => (x.clipRows π F m c i).post (g i).h
  obtain ⟨b,pb,tb⟩ := pos
  have d := AlbumLaw.archive c h
  have e := AlbumLaw.archive c k
  have ok := AlbumLaw.ready c h.full
  have pf := w.mono fun _ y => y.passport
  have cheap := v.cheap d.inStock e.inStock tb pf
  constructor
  refine d.dense.sample_unique_route ok.1 ok.2 e.inStock
    (v.admits j.passport.safe e.inStock) ?_
    (d.samples.via (d.valid.total _) e.inStock.inPrint.valid cheap.via)
    (j.passport.comp e.passport)
    (d.passport.comp (cheap.manifest tb pb pf))
  have lift := samples (R := R) d e j.includes (w.mono fun _ y => y.includes) (.id _)
    (z := z) (w.mono fun _ y _ => y.gen)
  exact lift.comp ⟨Graph.Rep.isoPre j.gen.some ((x.clips π F m).forget _)⟩

end Wardrobe

abbrev Years.rowScene (x : Years K S) (π : (W.bind Z).Reindex U) (F) (m : S.Records) (i) :=
  (x.pull (π.piece i)).scene (Z i) F (m.pull (π.piece i))

namespace Wardrobe

variable [AlbumLaw] [SealLaw] [BookLaw] (R : Wardrobe x) {q : R.out.Buttons} {t : ℕ → ℕ}
  {c' : Seal.Mode}

theorem check_across (c)
    (h : x.Choir π p s F m) (k : R.out.Choir π q t G n)
    (u : (relief F.plainHead.eff).Map (relief G.plainHead.eff))
    {z : (x.scene U F m).seed.Rep (R.out.venue U c' G n).C.Obj}
    (j : R.Includes U F m G n)
    (e : Nonempty (z ≅ ((R.out.scene U G n).gen c').pre (j.graph.box u)))
    {y : ∀ i, (x.rowScene π F m i).seed.Rep ((R.out.repeatBook π G n c').C i).Obj}
    (w : ∀ᶠ i in W.f, ∃ j : R.RowIncludes π F m G n i,
      Nonempty (y i ≅ (R.out.clipRows π G n c' i).pre (j.graph.box u))) :
    (x.scene U F m).CheckAcrossSample c z W (x.rowScene π F m) c
      (R.out.repeatBook π G n c').A y (x.scan π F m c) (R.out.scan π G n c') := by
  have a := AlbumLaw.archive c h
  have b := AlbumLaw.archive c' k
  refine a.dense.check_across (AlbumLaw.ready c h.full).1
    (a.valid.total _) a.samples ?_
  have d := R.samples (AlbumLaw.archive c' h) b j (w.mono fun _ r => r.choose) u
    (z := y) (w.mono fun _ r _ => r.choose_spec)
  exact d.issues.iso (fun _ => ⟨Iso.refl _⟩)
    ⟨Graph.Rep.isoPost (Graph.Rep.isoPre e.some.symm ((x.clips π F m).forget _)) _⟩

end Wardrobe
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
