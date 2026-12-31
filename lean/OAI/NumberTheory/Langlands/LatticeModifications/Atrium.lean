module

import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pass.Crossing

/-!
# Day face iso
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG PIT Supply Lab Shuttle

private theorem smallGen {ι : Type} {L : Lab ι} {A : Scene L}
    {m} (t : A.Tiny m) (i j) :
    (A.sec m).C.NoNeg ((A.gen m).obj i) ((A.gen m).obj j) := by
  obtain ⟨z,_,q⟩ := t Bool (fun | true => i | false => j) (show (0:ℝ) < 1/2 by norm_num)
  rw [DGCat.noNeg_shift]
  intro n hn
  let P := (A.sec m).P.price z
  have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  have l := P.low_mono ((P.low_shift_int n).mpr (q false).2)
    (show _ ≤ -(1/2) by linarith)
  have w := P.orth (q true).1 l
  exact ⟨fun a b => (w a).trans (w b).symm⟩

theorem dayPlusLaw [CanvasLaw] [CastLaw] [BookLaw] [DayLaw] [TicketLaw] :
    DayPlusLaw where
  valid {_ I K _ T} x U p s {d F m G} a b sub slots ad := by
    have ha : (x.stage U).Admission .direct F m G m 1 :=
      ⟨a.sale _ b (.self _ sub slots),ad⟩
    obtain ⟨ζ,hζ⟩ := Scene.tube_nonempty F.cone
    have red := ad.spec hζ
    have display := DMap.shows_one.mp (ha.points.shows ha.source.staffed.bench
      ha.target.staffed.bench hζ red)
    have t : (x.scene U G m).Tiny .direct := b.prod.valid.tiny _
    rw [← DMap.mk_rep (x.next U .direct F m G m)]
    refine Pass.cross (H := x.garden U G m) (A := F)
      (w := (x.garden U F m).st.starts) ha.includes
      a.gift.hinged ?_ (a.gift.read.post ?_) b.gift.read display
      ((ha.source.ready.complete .direct hζ).direct ?_)
      ((ha.target.ready.complete .direct red.mem).direct ?_)
      (a.gift.face (fun _ => id) rfl hζ ?_)
      (b.gift.face sub slots hζ red)
    · exact fun _ _ => smallGen t _ _
    · exact Graph.Rep.isoPre ha.gen.some (Graph.row _ _ _)
    · trivial
    · trivial
    · rw [Face.route_self]
      exact .self hζ

end OAI.NumberTheory.Langlands.LatticeModifications
