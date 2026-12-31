module

public import OAI.NumberTheory.Langlands.Billboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge.Good.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.DG.Db.DbPlay
import OAI.NumberTheory.Langlands.H0Move

/-!
# Billboard in the rank case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner

open DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] [Db.Law] {A : Ac.{0}} [Tensor A]
  {s : F.Setting} (l : F.Liner s)

abbrev board (L m) : F.studio.Gauge L m (Heart.step F.U s.H) :=
  ⟨l.view,Heart.coin _⟩

variable (c : s.Tinsel A) (r : (l.board L m).Ready)

abbrev placard : F.Prompt L m A :=
  ⟨s,l,Heart.coin _,r,c⟩

variable {l} {b : ℕ}

lemma Tracks.board [CanvasLaw] [CastLaw] (h : l.Tracks)
    (k : (Db.price s.E).Complete) (v : F.bill.Production L b) :
    Nonempty (l.board L m).Ready := by
  have e : (l.board L m).Good := ⟨Heart.tails _ k,h.scale⟩
  exact ⟨e.ready v.valid⟩

variable {c r}

lemma billboard [ScreenLaw] [F.U.CI] (h : (l.placard c r).Valid)
    (v : F.bill.Production L b) (w : c.action.Coherent) :
    ∃ p e, (l.placard c r).Billboard p e := by
  obtain ⟨p,k⟩ := Db.backs w h.good.scales
  have a : c.Amplifies (Heart.coin _) (p.performance k.coherent.sound) := by
    have m : Nonempty (c.action.ModData (p.performance k.coherent.sound).action
        (Heart.coin _).rise) := by
      rw [Play.perf_action]
      exact k.through
    refine ⟨m,r.tails.moveH0 (w := c.rank) ?_ m,?_⟩ <;>
      rw [Play.perf_action] <;> exact k.factor
  exact ⟨p,(l.placard c r).billboard p k.coherent a (ScreenLaw.go v h a)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner
