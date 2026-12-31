module

public import OAI.NumberTheory.Langlands.LatticeModifications.Illuminate
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow

/-! # Tickets via packed diagonal beams -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

-- Avoid projection backtracking through deferral's DG wrappers.
set_option backward.isDefEq.lazyProjDelta false

open Lab DG Probe _root_.CategoryTheory _root_.Filter

variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ}
  [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
  {M : Metal} {r x y : ℝ}
  {V : Venue K} {p : Route ι κ}
  {G : Graph}

namespace Light

variable (V L p)

abbrev defer (j : Light V.C M d) :
    Light (V.defer L p).C (Metal.pack UFrame.omega (fun _ => M)) d :=
  pack (V.deferCat L p).bup (fun _ => j)

variable {V L p}

omit [Fintype σ] in
theorem draws_after {C D : DGCat.{0}} {F : C ⟶ D} {j : Light D M d}
    {g : G.Rep C.Obj} {R} (h : Draws (F ≫ j) R g) : Draws j R (g.post F.h) :=
  ⟨h.some.ofIso (Graph.Rep.isoPost (g.postIso (F.hComp j)).symm _)⟩

namespace Softly

variable {j : Light V.C M d} (h : Softly V j t r)
  (v : V.License L p) (u : ∀ w, t.route w = p (s.route w))
  (m : M.Good)
include h v u m

theorem marquee {w} (hw : s.Soft L w) :
    Marquee (V.deferCat L p) (fun _ => j) (s.route w) w r := by
  have a := h (hw.map v.safe u)
  rw [u] at a
  refine ⟨fun _ => m, hw.closed, hw.1, a.pos, _, tendsto_const_nhds,
    Eventually.of_forall fun _ => ?_⟩
  exact (mul_one r).symm ▸ a

theorem arrayed : Arrayed (V.deferCat L p) (fun _ => j) s r :=
  fun _ hw hz => h.marquee v u m (Stencil.soft hw hz)

variable [PackLaw]

theorem defer : Softly (V.defer L p) (Light.defer L V p j) s r :=
  fun _ hw => (h.marquee v u m hw).pays v.stock.inPrint

theorem delay (c : s.Covers L) :
    V.delay L p ≫ Light.defer L V p j =
      Light.post (N := Metal.pack UFrame.omega (fun _ => M))
        j (Metal.bup UFrame.omega (fun _ => M)).diagonal := by
  refine Spin.diagonal (F := V.delay L p) (C := V.C)
    (K := (V.deferCat L p).bup) (j := j)
    (J := Light.defer L V p j) ?_ (V.exec_delay L p)
  exact (h.arrayed v u m).spin v.stock.inPrint c

theorem draws (c : s.Covers L)
    {g : G.Rep V.C.Obj} {R} (a : Draws j R g) :
    Draws (Light.defer L V p j) (R.post (Metal.bup UFrame.omega (fun _ => M)).diagonal.h)
      (g.post (V.delay L p).h) := by
  refine draws_after ?_
  rw [h.delay v u m c]
  exact draws_post a _

end Softly
end Light

omit [Fintype σ] in
theorem positive_post {R : Roll G (Line ℚ d) M.C.Obj}
    (h : (M.portrait d).Positive R)
    {N : Metal} {F : M.C ⟶ N.C}
    (f : F.Shows M.price N.price r) :
    (N.portrait d).Positive (R.post F.h) := by
  obtain ⟨a,b⟩ := h
  exact ⟨a, fun u => ⟨f.high (b u).1, f.low (b u).2⟩⟩

namespace Scene.Ready

variable {A : Scene L} {m : Seal.Mode} {g : A.seed.Rep V.C.Obj}
  [SealLaw] [PackLaw] [ComparisonAPI] [PrismLaw]
  (a : A.Ready) (c : s.Covers L)
  (v : V.License L p) (u : ∀ w, t.route w = p (s.route w))
include a c v u

theorem sold_softly (e : M.Good)
    {R} (pos : (M.portrait d).Positive R)
    (z : ProbeBeam L s R (A.sec m).P.price (A.gen m) x)
    (p0 : 0 < y)
    {j} (h : Light.Softly V j t y)
    (w : Light.Draws j R g) :
    A.SoldAt m V p g (x/y) := by
  have i := e.shows_pack (U := UFrame.omega)
  have b := z.post (N := Metal.pack UFrame.omega (fun _ => M)) e i
  rw [mul_one] at b
  exact ⟨_, a.lift_beam (v.seats m) c (Metal.pack_good fun _ => e)
    (positive_post pos i) p0 b
    ⟨_, (h.defer v u e).shines v.staffed.bench, h.draws v u e c w⟩⟩

variable {H : Heart} {b : ℕ} (ab : (A.sec m).P.Bench b)
    {R : Roll A.seed (Line ℚ d) H.C}
    (k : R.High)
    (h : (A.sec m).Feeds (A.gen m) s R x)
include ab k h

theorem sold_fed {Y : Mint H} (i : Y.Good 1)
    (p0 : 0 < y)
    {j} (w : Light.Softly V j t y)
    (w' : Light.Draws j (R.post Y.up) g) :
    A.SoldAt m V p g (x/y) :=
  a.sold_softly c v u i.metal (k.positive Y) (h.beam ab i) p0 w w'

theorem sold_feeds [MintLaw]
    (f : V.Feeds g t R y) :
    A.SoldAt m V p g (x/y) := by
  have i := H.master.toGood
  obtain ⟨_,w,w'⟩ := f.feeds_one i
  exact a.sold_fed c v u ab k h i f.pos w w'

end Scene.Ready
end OAI.NumberTheory.Langlands.LatticeModifications
