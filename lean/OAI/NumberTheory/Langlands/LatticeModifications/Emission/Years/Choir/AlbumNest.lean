module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Album
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Nest.NestSample
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Good.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Broadcast
import OAI.NumberTheory.Langlands.BookUtil

/-! # Nested scans -/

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
  {p : x.Buttons} {s : ℕ → ℕ} {F G : Face} {m n : S.Records}
  {c : Seal.Mode}

namespace Years

variable {J : Type} {V : UFrame J} {J' : J → Type} {V' : ∀ j, UFrame (J' j)}
    {π : (V.bind V').Reindex U} {r : (W.bind Z).Reindex V}

omit [Serre.Available.{0}] in
theorem Choir.inner_rows :
    let σ := π.comp (r.spreadsSample V')
    x.Choir π p s F m → x.Choir σ p s F m → (∀ᶠ i in W.f, (Z i).CI) →
    ∀ᶠ i in W.f, (x.pull (σ.piece i)).Choir (W := Z i) (Z := fun h => V' (r ⟨i,h⟩))
      (.id _) (p.pull (σ.piece i)) s F (m.pull (σ.piece i)) := by
  intro σ a b h
  have e := W.eventually_bind.mp (r.tendsto.eventually a.rows)
  filter_upwards [h,b.rows,e] with i ci full rows
  exact ⟨ci,Function.bijective_id,full,rows⟩

variable [AlbumLaw] [SealLaw] [BookLaw] [Price.InitialAPI] [SplitLaw]

theorem Choir.nested (c) :
    let σ := π.comp (r.spreadsSample V')
    let t : Stack W Z V (orth F) := ⟨r,(x.repeatBook π F m c).A⟩
    let B := x.repeatBook σ F m c
    let k : ∀ i, B.C i ⟶ (t.row i).book.C := fun i =>
      (x.pull (σ.piece i)).scan (W := Z i) (Z := fun h => V' (r ⟨i,h⟩))
        (.id _) F (m.pull (σ.piece i)) c
    x.Choir π p s F m → x.Choir σ p s F m → (∀ᶠ i in W.f, (Z i).CI) →
      CommSq (x.scan σ F m c) (x.scan π F m c)
        (B.bup.send t.N id k) t.split := by
  intro σ t B k h j e
  have a := AlbumLaw.archive c h
  have b := AlbumLaw.archive c j
  have rows := (Choir.inner_rows h j e).mono fun _ q => AlbumLaw.archive c q
  let n : (x.clips π F m).Nest t.r :=
    ⟨(x.clips σ F m).row,a.valid,b.valid,fun i _ => (Z i).eventually_bind⟩
  have g : t.Good (F.light s) :=
    ⟨a.inStock,rows.mono fun _ q => q.inStock,j.ci⟩
  have pf : ∀ᶠ i in W.f, (B.A i).Passport (t.nested.A i) (.id ↥F) 1 (k i) :=
    rows.mono fun _ q => q.passport
  have w := Window.id W t.nested.A
  have rate : Tendsto (fun _ => (1 : ℝ)) W.f (nhds 1) := tendsto_const_nhds
  have cheap := w.cheap b.inStock g.nested rate pf
  have ok := AlbumLaw.ready c j.full
  constructor
  refine b.ice.sample_unique_route ok.1 ok.2 g.nested (w.admits a.passport.safe g.nested)
    ?_ (n.samples_early g a.samples (A := B.C) (z := x.clipRows σ F m c) (k := k)
      (rows.mono fun _ q => q.samples))
    (b.passport.comp (cheap.manifest rate one_pos pf)) (a.passport.comp g.passport)
  exact (n.samples_mid b.inStock.inPrint.valid b.samples).via (n.lift_total _)
    g.nested.inPrint.valid cheap.via

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
