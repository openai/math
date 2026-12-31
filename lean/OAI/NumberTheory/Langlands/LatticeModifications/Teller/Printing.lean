module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Slug
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof
public import OAI.NumberTheory.Langlands.LatticeModifications.CashLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Matrix
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vend
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Lining
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Printing the alternative wage and receipts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab PIT Wall Chord

namespace Teller

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {Y : Mint b.B.reader.heart}
    {n : ℕ}
    [CanvasLaw] [CastLaw] (u : b.On n) (y : Y.Good 1)

namespace Berth.On
include u y

lemma prices : b.B.test.Priced Y.metal.price n :=
  u.studio.priced y

lemma roomReady : ((b.tillOver Y (u.prices y).feasible).room (b.B.studio.shadow Y)).Ready :=
  fun _ hz => (u.prices y).complete (by rw [u.cone]; exact hz)

private lemma tiny (m) :
    ((b.tillOver Y (u.prices y).feasible).room (b.B.studio.shadow Y)).Tiny m := by
  intro J _ v ε e
  obtain ⟨z,hz,h⟩ := u.studio.tiny m J v e
  have hz' := u.bond.healthy.tube_footing hz
  have a := u.studio.look m y
  have f := (u.roomReady y).see m
  let Q := (b.tillOver Y (u.prices y).feasible).home.P.price z
  refine ⟨z,hz',fun j => ?_⟩
  let i := Graph.Rep.isoAt (a.gen.some ≪≫ f.gen.some.symm) (v j)
  exact ⟨(f.shows hz').high_iff.mp (Q.high_iso ((a.shows hz).high (h j).1) i),
    (f.shows hz').low_iff.mp (Q.low_iso ((a.shows hz).low (h j).2) i)⟩

variable [SparkLaw]

lemma sparks (d : P.E) :
    b.B.Spark Y (u.prices y).feasible (u.tilt d) (P.desk.v d)
      ((b.tillOver Y (u.prices y).feasible).mark d) :=
  SparkLaw.spark u.bond u.polished.toStocked y _ _

omit [SparkLaw] in
lemma footingLeg (m) :
    (b.scene.sec m).Leg (b.tillOver Y (u.prices y).feasible).home P.footing.cone
      (.id _) (.id _) (b.B.studio.look Y P.footing.cone m) 1 := by
  change Venue.Leg _ ((b.B.test.venue Y.metal.price (u.prices y).feasible).over P.cone) _ _ _ _ _
  rw [← u.cone]
  exact fun _ hz => (u.studio.passport m y).quotes hz

lemma drives (d : P.E) :
    Drives (Q := b.B.grove.graph) (b.tillOver Y (u.prices y).feasible).home (u.tilt d)
      (b.B.studio.shadow Y) (P.desk.v d) ((b.tillOver Y (u.prices y).feasible).mark d) := by
  change Drives ((b.B.test.venue Y.metal.price (u.prices y).feasible).over P.cone) _ _ _ _
  rw [← u.cone]
  exact u.sparks y d

variable [PlayLaw]

lemma footingShow (m) :
    (b.tillOver Y (u.prices y).feasible).Showcase (b.scene.sec m)
      (b.B.studio.look Y P.footing.cone m) := by
  refine ⟨Venue.staffed (u.studio.bench m), u.bond.healthy.tube_footing, u.footingLeg y m, fun d => ?_⟩
  obtain ⟨a,h⟩ := u.exists_strong m d
  exact ⟨a,h.square u.studio y (u.sparks y d)⟩

variable [CashLaw] [BookLaw] [Price.InitialAPI]

theorem reissue {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds} {m}
    (a : A.Ready) (p : b.Paid) (h : (b.passbook A i).Valid m n)
    (sold : A.SoldAt m (b.passbook A i).till.home P.dir.old (b.passbook A i).seed 1) :
    (b.logOver i Y (u.prices y).feasible).Reprints (b.passbook A i) m n := by
  rw [b.passbook_eq _ _ u.fea] at h sold ⊢
  have x := (Heart.master b.B.reader.heart).toGood
  refine Scene.Passbook.reprints a P.safe_footing h sold
    (CashLaw.valid _ (Counter.FullBond.covenant p u.polished.rich) y.metal.complete)
    (u.footingShow x m) (u.footingShow y m)
    (x := (b.scene.gen m).pre i)
    ⟨Graph.Rep.isoPre (u.studio.look m x).gen.some i⟩
    ⟨Graph.Rep.isoPre (u.studio.look m y).gen.some i⟩ ?_
  intro d
  obtain ⟨mark,t⟩ := u.exists_strong m d
  exact ⟨mark,t.square u.studio x (u.sparks x d), t.square u.studio y (u.sparks y d)⟩

end Berth.On

variable [PlayLaw] [SparkLaw]
    [CashLaw] [BookLaw] [Price.InitialAPI]

theorem giveImprintLaw : ImprintLaw where
  imprinted a u p h sold y := by
    have r := u.reissue y a p h sold
    exact ⟨u.prices y, u.studio.toCorrect.shadow y, r,
      Till.receipt a r.valid r.sold (u.roomReady y) (fun m =>
        Till.room_showcase r.valid.valid.toReady (u.roomReady y) (u.tiny y m) (u.drives y))⟩

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
