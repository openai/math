module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintComp
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EyeCredit
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch

/-!
# Change records via the joint records
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open Cuisine Tide Stereo Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable [Db.Law] {e : Spool f U} {S : Stall f U Z}

variable [CoreLaw]

namespace Stall

private lemma Window.day_x (h : S.Window) :
    Daytime f U S.t.fx S.m S.c S.s :=
  let ⟨_,a⟩ := h.ready.l.age
  CoreLaw.day h.inert a _

private lemma Window.day_y (h : S.Window) :
    Daytime f U S.t.fy S.m S.c S.s :=
  let ⟨_,a⟩ := h.ready.r.age
  CoreLaw.day h.inert a _

private lemma Window.eyes (h : S.Window) (e : Spool f U) : Nonempty (S.X e) ∧ Nonempty (S.Y e) :=
  exists_bare h.inert h.sound h.ready e

variable {n z : f.records I}
  {r : Recipe U (f.lamp n) Z} {k : Recipe U (f.lamp z) Z}

omit [CoreLaw] in
private lemma plays_of_stock [Auctioneer] (h : S.Stock) (x : S.X e) (y : S.Y e) :
    (S.deal x y).Plays S.bank :=
  Auctioneer.bare h.ready h.inert h.sound h.active h.good h.punch h.up h.up
    x.mount y.mount x.isOpen y.isOpen fun i j =>
      let w := Sponge.pair_wide h.sound i.ok.sel j.ok.sel
      ⟨w,w⟩

section
variable [Pair.Illum.PanLaw]

private lemma ascent_fixed (S : Stall f U Z) (z k)
    (h : S.Window) (u : (S.change z k).Window)
    (g : S.Moves z k)
    (a : (f.years I).Incl U S.p S.s S.t.fx S.m z 1)
    (b : (f.years I).Incl U S.p S.s S.t.fy S.m z 1)
    (x : S.X e) (y : S.Y e)
    (v : (S.change z k).X e) (w : (S.change z k).Y e) :
    Footprint x y v w
      ((bareDepot _ S.c).incl U (f.years I) S.t.fx S.m z)
      ((bareDepot _ S.c).incl U (f.years I) S.t.fy S.m z)
      (S.deal x y) ((S.change z k).deal v w) :=
  (S.change z k).ascent _ _ S.m S.r (full_left u.sound) (full_right u.sound)
    a.aug b.aug (Theme.Show.admits_here ..) (Theme.Show.admits_here ..)
    h u g x y v w

private lemma via_joint
    (h : S.Window) (h' : (S.change n r).Window) (u : (S.change z k).Window)
    (g : S.Moves z k) (g' : (S.change n r).Moves z k)
    {gx gy} (a : S.Step n z S.t.fx gx) (b : S.Step n z S.t.fy gy)
    (x : S.X e) (y : S.Y e)
    (X : (S.change n r).X e) (Y : (S.change n r).Y e) :
    Footprint x y X Y gx gy (S.deal x y) ((S.change n r).deal X Y) := by
  obtain ⟨⟨v⟩,⟨w⟩⟩ := u.eyes e
  have l := S.ascent_fixed z k h u g a.left b.left x y v w
  have m : Footprint X Y v w
      ((bareDepot _ S.c).incl U (f.years I) S.t.fx n z)
      ((bareDepot _ S.c).incl U (f.years I) S.t.fy n z)
      ((S.change n r).deal X Y) ((S.change z k).deal v w) :=
    (S.change n r).ascent_fixed z k h' u g' a.right b.right X Y v w
  exact l.of_leg m a.iso b.iso
    (present_of_day _ _ h'.day_x fun _ => id)
    (present_of_day _ _ h'.day_y fun _ => id) a.eq b.eq

end

variable [Coast]

private lemma stock_of_footprint (h : S.Window) (u : (S.change n r).Stock)
    {x : S.X e} {y : S.Y e}
    {X : (S.change n r).X e} {Y : (S.change n r).Y e}
    {gx gy} (fp : Footprint x y X Y gx gy (S.deal x y) ((S.change n r).deal X Y)) :
    S.Stock := by
  refine h.stock ?_
  have c := (punch_iff_eye X Y
    (u.window.day_x.movie X.finder).toPerspective
    (u.window.day_y.movie Y.finder).toPerspective
    u.ready u.inert u.good (Async.switching u.high)).mp u.punch
  apply (punch_iff_eye x y (h.day_x.movie x.finder).toPerspective
    (h.day_y.movie y.finder).toPerspective h.ready h.inert h.good (Async.switching h.high)).mpr
  obtain ⟨p, q, t⟩ := fp
  intro i j z
  obtain ⟨k, hk⟩ := p.present i
  obtain ⟨l, hl⟩ := q.present j
  obtain ⟨_, a⟩ := p.lift i k hk
  obtain ⟨_, b⟩ := q.lift j l hl
  exact (credit_iff e.toEcho h.inert ((t a b).2 z)).mpr (c k l z)

variable [Pair.Illum.PanLaw] [Auctioneer] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]

lemma change_step (h : S.Window) (h' : (S.change n r).Window) (u : (S.change z k).Window)
    (g : S.Moves z k) (g' : (S.change n r).Moves z k)
    {gx gy} (a : S.Step n z S.t.fx gx) (b : S.Step n z S.t.fy gy) :
    S.Change n r gx gy := by
  have stock : (S.change n r).Stock → S.Stock := by
    obtain ⟨e⟩ := h.day_x.spool
    obtain ⟨⟨x⟩,⟨y⟩⟩ := h.eyes e
    obtain ⟨⟨X⟩,⟨Y⟩⟩ := h'.eyes e
    exact fun k => stock_of_footprint h k (via_joint h h' u g g' a b x y X Y)
  refine ⟨via_joint h h' u g g' a b, stock, ?_⟩
  intro iso k e x y X Y _ _ hX hY hx hy
  have : @IsIso DGCat _ y.O.venue.C Y.O.venue.C gy := iso
  exact (via_joint h h' u g g' a b x y X Y).color_of_x h.inert
    (plays_of_stock (stock k) x y) (plays_of_stock k X Y) hx hy hX hY
    (present_of_day _ _ h.day_x fun _ => id)

end Stall
end OAI.NumberTheory.Langlands.LatticeModifications.Single
