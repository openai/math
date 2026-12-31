module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Choir.AlbumSpread
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AlbumLoan

/-! # Scan Rules -/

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

theorem albumPlay [DayLaw] [AlbumLaw] [SealLaw] [BookLaw] [Price.InitialAPI] :
    (bareDepot K c).ScanRules x π p s where
  passport h := (AlbumLaw.archive c h).passport
  incl {F m n a r} ci bij pos f g := by
    have h : x.Choir π p s F m := ⟨ci,bij,f.src,g.mono fun _ v => v.src⟩
    have k : x.Choir π p s F n := ⟨ci,bij,f.tgt,g.mono fun _ v => v.tgt⟩
    exact (ownLoan (f.admission c)).scan h k pos
      (g.mono fun _ v => ownLoan (v.admission c))
      (by rw [F.route_self]; exact Window.id _ _)
  enter {F G m} ci bij w f g := by
    have h : x.Choir π p s F m := ⟨ci,bij,f.src,g.mono fun _ v => v.src⟩
    have k : x.Choir π p s G m := ⟨ci,bij,f.tgt,g.mono fun _ v => v.tgt⟩
    have pos : PosRate W (fun _ => 1) := ⟨_,one_pos,tendsto_const_nhds⟩
    exact (ownLoan f.admission).scan h k pos (g.mono fun _ v => ownLoan v.admission) w
  spread := Years.Choir.spread c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
