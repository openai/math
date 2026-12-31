module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Past
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.BUP.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Serves

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe
open scoped Ac

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

namespace Light

variable {A : Graph} {σ : Type} {d : σ → ℕ}
    {H K : Heart} {M N : Metal}

structure Reading (A : Graph) (d : σ → ℕ) (M : Metal) where
  C : DGCat.{0}
  light : Light C M d
  g : A.Rep C.Obj

/-- Same measurement of an indicated graph representation,
after common coefficient transport. -/
def Track (j : Reading A d M) (k : Reading A d N) :=
  ∃ (P : Metal) (f : M.C ⟶ P.C) (l : N.C ⟶ P.C), P.Good ∧
    f.Shows M.price P.price 1 ∧ l.Shows N.price P.price 1 ∧
    Nonempty (j.g.post (post (N := P) j.light f).h ≅ k.g.post (post (N := P) k.light l).h)

def Steady (j : (X : Mint H) → Reading A d X.metal) :=
  ∀ {X Y : Mint H}, X.Master → Y.Good 1 → Track (j X) (j Y)

/-- Agreement across mints. With Masters present, all unit mints connected
by zigzags of Tracks. -/
structure Attuned (j : (X : Mint H) → Reading A d X.metal)
    (k : (Y : Mint K) → Reading A d Y.metal) : Prop where
  left : Steady j
  right : Steady k
  across {Y : Mint K} : Y.Master → ∃ X : Mint H, X.Good 1 ∧ Track (j X) (k Y)

variable [PrismLaw] [Fintype σ]
    {j : (X : Mint H) → Reading A d X.metal} {k : (Y : Mint K) → Reading A d Y.metal}
    {R : Roll A (Line ℚ d) H.C} {S : Roll A (Line ℚ d) K.C}

private theorem steady (high : R.High)
    (h : ∀ X : Mint H, X.Good 1 → Draws (j X).light (R.post X.up) (j X).g) :
    Steady j := by
  intro X Y x y
  obtain ⟨P, p, f, l, f₀, l₀, ⟨i⟩⟩ := x.common y
  refine ⟨P, f, l, p, f₀, l₀, (PrismLaw.clean d p).unique
    (positive_post (high.positive X) f₀) (draws_post (h X x.toGood) f) ?_⟩
  exact ⟨(draws_post (N := P) (h Y y) l).some.restrict (R.matchPost i.symm)⟩

private theorem attuned {p : AF H.C K.C} {q : AF K.C K.C}
    (high : R.High) (pp : p.Scales 1) (s : q.Scales 1)
    (m : (S.post q.inRoll).Match (R.post p.inRoll))
    (j₁ : ∀ X : Mint H, X.Good 1 → Draws (j X).light (R.post X.up) (j X).g)
    (k₁ : ∀ Y : Mint K, Y.Good 1 → Draws (k Y).light (S.post Y.up) (k Y).g) :
    Attuned j k := by
  refine ⟨steady high j₁, steady (R := S) (fun a => (high a).mono fun _ => m.live) k₁, ?_⟩
  intro Y y
  have x := y.toGood.pull_one pp
  refine ⟨Y.pull p, x, ?_⟩
  obtain ⟨N, n, l, f, l₀, f₀, ⟨i⟩⟩ := y.common (y.toGood.pull_one s)
  refine ⟨N, f, l, n, f₀, l₀,
    (PrismLaw.clean d n).unique (positive_post (high.positive (Y.pull p)) f₀)
      (draws_post (j₁ _ x) f) ?_⟩
  exact ⟨(draws_post (N := N) (k₁ Y y.toGood) l).some.restrict
    ((S.matchPost i).trans ((m.post Y.up).post f.h))⟩

end Light

namespace PIT.Welcome

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}
    [AddCommGroup D] [AddCommGroup E]
    {B : Playbill M D ι} {C : Playbill (M.revise R) E κ} {φ : D →+ E}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι} {t : Lab.Stencil σ κ}
    {a : Abacus M D (Line ℚ d)} {b : Abacus (M.revise R) E (Line ℚ d)}
    {f : B.seeds.Map C.seeds} {L : Lab ι} {K : Lab κ} {n k : ℕ}

variable [CanvasLaw] [CastLaw]

private theorem attuned (w : Welcome B C φ)
    (l : Slider B C φ f a b) (h : a.Valid B s 1 (.id _))
    (g : b.Valid C t 1 f)
    (u : B.Production L n) (v : C.Polished K k)
    (base : a.reset B = a) (high : (a.roll B).High) (m : Seal.Mode) :
    Light.Attuned
      (fun X : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart =>
        ⟨_, B.studio.lamp L m X h.calibrated.pencil, (B.scene L).gen m⟩)
      (fun Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint C.reader.heart =>
        ⟨_, g.calibrated.pencil.light Y.metal, (C.studio.shadow Y).pre f⟩) := by
  have e := w.slides l u.basic v.basic (h.loaded u.toSetup) (g.loaded v.toSetup)
  obtain ⟨q, z, ⟨i⟩⟩ := v.switch g.calibrated.toRuns g.toPlaced
  refine Light.attuned high w.login.scales z (i.trans e) ?_ ?_
  · intro X x
    have j := u.draws m x h.calibrated
    change Light.Draws _ (((a.reset B).roll B).post _) _ at j
    rw [base] at j
    exact j
  · intro Y y
    have d₀ := g.calibrated.pencil.draws _ (v.toStocked.correct.shadow y)
    have d₁ := v.toStocked.cast.abacus g.calibrated.toRuns
    exact Light.draws_pre (R := ((b.reset C).roll C).post Y.up)
      ⟨d₀.some.restrict (d₁.post Y.up)⟩ f

end PIT.Welcome

namespace Teller.Deposit.Retained

open PIT Wall Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {T : Theme I} {x : Years K T} {U : UFrame I}
    {F G : Face} {m n : T.Records}
    {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ} {d : Deck U}
    {R : Roster} {S : Wall.Shape R} {P : Counter S G}
    {D : Deposit (n.station U G) (x.wide p n) P}
    {i : (x.stage U).Includes F m G n}
    {w : x.Daywheel b j m F}

/-- Recover earlier horizontal generator measurements in a paid setting,
at the retained probe. After common metal transport (zigzags); arrow comparison in
the homotopy category. -/
theorem recovered [CanvasLaw] [CastLaw] [DayLaw] [DepositLaw]
    (e : D.Retained 1 i w)
    (age : x.Age U b j d F m)
    (h : D.Fits b j)
    (c : Seal.Mode) :
    Light.Attuned
      (fun X : Mint ((x.stage U).bill F m).reader.heart =>
        ⟨_, ((x.stage U).bill F m).studio.lamp F.cone c X e.src.calibrated.pencil,
          (((x.stage U).bill F m).scene F.cone).gen c⟩)
      (fun Y : Mint D.paint.bill.reader.heart =>
        ⟨_, e.tgt.calibrated.pencil.light Y.metal, (D.paint.bill.studio.shadow Y).pre (D.pastDoor i)⟩) :=
  e.welcome.attuned e.slider e.src (inv_one (G := ℝ) ▸ e.tgt) age.polished.toProduction
    h.served.polished rfl e.link.high c

/-- For pricing at the retained probes via `Earlier`. -/
theorem ready_for_prices [DayLaw] [DepositLaw]
    (age : x.Age U b j d F m)
    (h : D.Fits b j) :
    ((x.stage U).bill F m).Polished F.cone (F.light j) ∧
    (P.dir.old.comp (F.route G)).Safe F.cone P.cone ∧
    D.berth.On (G.light j) :=
  ⟨age.polished, h.healthy.valid.safe.comp (F.safe_route G), h.served.on_⟩

end Teller.Deposit.Retained

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG _root_.Filter

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {V : M.Venue} {p : Lab.Route ι κ}
    {g : A.seed.Rep V.C.Obj} {r : ℝ} {F : (A.sec m).C ⟶ (V.defer L p).C}

set_option backward.isDefEq.lazyProjDelta false

/-- Assembly by the ticket on the generators really issues
the constant target representation. -/
theorem Ticket.issues_gen (h : A.Ticket m V p g r F) :
    (V.deferCat L p).bup.Issues (fun _ => g) ((A.gen m).post F.h) :=
  ((V.exec_delay L p).issues g).iso
    (fun _ => ⟨g.postIso (DMap.hId _)⟩) ⟨h.gen.some.symm⟩

/-- The `VenueHelp.Ships` predicate for the constant representatives
at each generator, unfolded here. -/
theorem Ticket.ships_gen (h : A.Ticket m V p g r F) (v : A.seed.Obj) :
    ∃ x : (V.deferCat L p).bup.pre.Obj,
      (x.1 = fun _ => g.obj v) ∧
      Nonempty ((V.deferCat L p).bup.ob x ≅ F.h.obj ((A.gen m).obj v)) := by
  -- As in Lab.Venue.DelayArrow exec_delay, constant is bounded
  have b : (V.deferCat L p).bup.Bulk (fun _ => g.obj v) := by
    obtain ⟨a, b, k⟩ := (V.P.price M.base).bounded (g.obj v)
    exact ⟨⟨a, b, Eventually.of_forall fun _ => k⟩, ((V.deferCat L p).bid L.base 0 (g.obj v)).m,
      Eventually.of_forall fun _ => le_rfl⟩
  have i := (V.exec_delay L p).obj (g.obj v) ⟨_, b⟩ fun _ => ⟨DMap.objId _ _⟩
  exact ⟨⟨_, b⟩, rfl, ⟨(Graph.Rep.isoAt h.gen.some v ≪≫ i.some).symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
