module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlatProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuditoriumAPI.Auditorium
public import OAI.NumberTheory.Langlands.AG.ChartBuild.PerfectPoint

/-! # Lyric legibility on tunes -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AG Space

theorem lyricTuneProof (R : Roster) [Plumbing R] [AuditoriumAPI R]
    [ChartedAPI R.k] [ChartBuild.Covers R.k] [AmpleAPI] [AffineSpreadLaw]
    (hm : ∀ (ι : Type) [Finite ι], PerfectQP (R.meadow ι)) :
    LyricTune R where
  carries := by
    intro S O σ _ Y D r F C hy ct m A _ _ _ _ _ _ x w
    obtain ⟨y,h₁,h₂⟩ := AuditoriumAPI.seated hy.layer r ct.pos x
    let a := fun z => (x.map (F.eval z)).toFramed
    constructor
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro d
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp y.isLocallyConstant d]
        with d' hd
      funext z
      have arrive := ct.arrived d' (a z) (w.atPt z)
      have eq := (Plumbing.unique hy.layer r ct.pos _ _).unique arrive.layer (h₂ d' (F.eval z))
      have p : ct.pt d' (a z) (w.atPt z) = ct.pt d (a z) (w.atPt z) := by
        refine (ct.unique ..).unique ⟨?_,arrive.vec⟩ (ct.arrived ..)
        rw [eq,show y d' = y d from hd]
        exact h₂ ..
      rw [ct.recite_apply,ct.recite_apply]
      congr 2
    · intro d
      obtain ⟨B,b,g,u,eq⟩ := ChartBuild.factor_perfect_point R.p hy.layer.charted (y d)
      refine (lyric_bazaar (ct := ct) a d w hy (hm σ) g b u ?_ ?_ m).1
      · rw [eq]; exact h₁ d
      · intro z
        have t := h₂ d (F.eval z)
        erw [← eq, ← g.naturality] at t
        exact t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
