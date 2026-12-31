module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.SparkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Extra
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Seat
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg.Insertion
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Poster
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vend

/-!
# A Linotype receipt even with all display arrows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory

open Lab

namespace Scene

variable [Price.InitialAPI] [BookLaw]
    {ι κ : Type} {L : Lab ι} {M N : Lab κ}
    {A : Scene L} {m : Seal.Mode}
    {p : Route ι κ}

private theorem seat [SealLaw]
    {V : Venue M} {W : Venue N} {F : V.C ⟶ W.C}
    {g : A.seed.Rep V.C.Obj} {g' : A.seed.Rep W.C.Obj}
    (a : A.Ready) (v : V.License L p) (w : W.License L p)
    (inc : M.tube ⊆ N.tube) (h : V.Leg W M (.id κ) (.id κ) F 1)
    (i : g.post F.h ≅ g') (sold : A.SoldAt m W p g' 1) :
    A.Seat m V W p g g' F := by
  refine ⟨(a.soldAt_leg v w (h.restrict v.safe)).mpr ?_, VenueHelp.ships v, ?_⟩
  · simpa only [mul_one] using sold.of_iso i.symm
  · intro f X Y t s
    obtain ⟨f',t',s'⟩ := h.insert_of_tube v w inc t s
    exact ⟨f',t'.of_iso (Graph.Rep.isoPost i _),s'⟩

private theorem seatThrough [CanvasLaw] [Finite ι]
    {U : Studio κ} {Y : Mint U.heart} {n : ℕ}
    {E : U.Expanse Y} {i : A.seed.Map U.seed} {k : Seal.Mode}
    (a : A.Ready) (v : U.Valid M n) (s : p.Safe L M) (y : Y.Good 1)
    (sold : A.SoldAt m (E.venue k) p ((E.gen k).pre (i.comp E.incl)) 1) :
    A.SeatThrough m p E i k M := by
  have := v.rich.finite
  have r := E.earned k v y
  have b := r.passport (k := k) le_rfl
  exact seat a ((Venue.staffed (v.bench k)).license s)
    ((Venue.staffed r.bench).license (b.safe.comp s)) v.inside
    (fun _ hz => b.quotes hz) (Graph.Rep.isoPre (r.pass le_rfl).some i) sold

end Scene

namespace Teller

open PIT Wall Chord Studio

variable [CanvasLaw] [CastLaw] [PlayLaw] [SparkLaw]
    [BookLaw] [Price.InitialAPI]
    {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {Y : Mint b.B.reader.heart} {n : ℕ}

theorem Berth.On.receipt_wide (u : b.On n) (y : Y.Good 1)
    {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds} {m}
    (a : A.Ready) (h : b.Imprinted i Y m n) (p : b.B.test.Feasible Y.metal.C) :
    let E := Expanse.wide b.B.studio Y p
    (b.tillOver Y p).Receipt E.scene.eval (i.comp E.incl) m := by
  intro E
  let T := b.tillOver Y p
  have v := h.reprints.valid
  have w : (T.room E.scene.eval).Ready := u.roomReady y
  refine Till.receipt a v h.reprints.sold w (fun k => ?_)
  have s : T.Spinning E.scene.eval.obj := Till.spinning (u.drives y)
  refine s.showcase (fun _ _ f => ⟨f,rfl⟩) w v.valid.toReady ?_
  change Scene.Tiny ⟨E.scene.house.over P.cone, E.scene.seed, E.scene.eval⟩ k
  rw [← u.cone]
  exact E.tiny k u.studio y

private theorem Berth.On.seat_wide (u : b.On n) (y : Y.Good 1)
    {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds} {m}
    (a : A.Ready) (h : b.Imprinted i Y m n) (p : b.B.test.Feasible Y.metal.C)
    {N : Lab P.ι} {n' : ℕ} (v : b.B.studio.Valid N n') (s : P.dir.old.Safe (orthant σ) N) (k) :
    let E := Expanse.wide b.B.studio Y p
    A.SeatThrough m P.dir.old E i k N := by
  intro E
  apply Scene.seatThrough a v s y
  let Q (L : Lab P.ι) : Scene L := ⟨E.scene.house.over L, E.scene.seed, E.scene.eval⟩
  change A.SoldAt m ((Q b.B.test.cone).sec k) P.dir.old
    (((Q b.B.test.cone).gen k).pre (i.comp E.incl)) 1
  rw [u.cone]
  exact (u.receipt_wide y a h p).sold k

end Teller

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.broadside [DayLaw] [AngleLaw] [DepositLaw] [ImprintLaw]
    [CanvasLaw] [CastLaw] [Chord.PlayLaw] [SparkLaw] [Lab.BookLaw] [Price.InitialAPI]
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1)
    (p : D.berth.B.test.Feasible Y.metal.C) :
    let E := Studio.Expanse.wide D.berth.B.studio Y p
    (D.berth.tillOver Y p).Receipt (A := x.scene U F m)
      E.scene.eval (D.door.comp E.incl) c :=
  h.served.on_.receipt_wide good (h.age.choose_spec.lights c).ready (h.imprinted c good) p

theorem Fits.seating [DayLaw] [AngleLaw] [DepositLaw] [ImprintLaw]
    [CanvasLaw] [CastLaw] [Chord.PlayLaw] [SparkLaw] [BookLaw] [Price.InitialAPI]
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1)
    (p : D.berth.B.test.Feasible Y.metal.C)
    {N : Lab P.ι} {n : ℕ} (v : D.berth.B.studio.Valid N n)
    (s : P.dir.old.Safe (Lab.orthant F) N) (k) :
    let E := Studio.Expanse.wide D.berth.B.studio Y p
    (x.scene U F m).SeatThrough c P.dir.old E D.door k N :=
  h.served.on_.seat_wide good (h.age.choose_spec.lights c).ready
    (h.imprinted c good) p v s k

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
