module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Point
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Peak

/-!
# Moving around

Our running observation:

* Suppose a motion takes the page function field into another and is over
  a local Galois element.
* Consider a seat and its transform, giving points x,y of the two pages.
  If y is away from the cusps, then the motion takes the local ring at x
  into that at y.

This uses only the cuts and normalization. We also have some other
variants, including the simple one for deck transformations (at all
points) and another useful when a vertical residue action is known.

The basic formalism for motion is `Sends a R S`; note that for a given
destination y the source x is determined. And we get to act on values in
the ambient field, no need to explicitly transport elements of local
rings.

Also, we can always arrange the extension of function fields, by taking the
destination page high enough.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable [FiberAPI]

variable {a : CX}

namespace Seat
variable (r : Seat q)

lemma push_pull (a : CX) : (r.push a⁻¹).push a = r :=
  Seat.ext (slide_slide_inv a r.w)

lemma pull_push (a : CX) : (r.push a).push a⁻¹ = r :=
  Seat.ext (slide_inv_slide a r.w)

lemma cusp (a : CX) : Cusp (r.push a).w ↔ Cusp r.w :=
  cusp_ride r.place a⁻¹

end Seat

variable {A E : Page q} {x : A.Point} {y : E.Point}

namespace Sends

lemma pull_seat (h : Sends a x.R y.R)
    {r} (e : E.land r = y) :
    A.land (r.push a⁻¹) = x := by
  subst y
  refine Page.land_eq fun f hx => (mem_disk (Seat.na _)).mpr ?_
  rw [Seat.push_inv_w]
  exact (mem_disk r.na).mp (E.land_i r (h hx))

lemma unique (h : Sends a x.R y.R)
    {z : A.Point} (k : Sends a z.R y.R) : x = z :=
  (h.pull_seat y.lands).symm.trans (k.pull_seat y.lands)

lemma pull_sail (h : Sends a x.R y.R) (g : a ∈ harbor q)
    {s} (i : y.On s) : x.On (s.push (inv_mem g)) :=
  ⟨Sail.cut _, fun f hx => (mem_disk (Sail.na _)).mpr
    ((s.push_inv g f).trans_le (y.cuts.bound i (h hx)))⟩

lemma m (h : Sends a x.R y.R) (g : a ∈ harbor q) :
    Sends a x.m y.m := by
  intro f hx
  have : a • f ∈ y.seat.P :=
    y.seat.push_pull a ▸
      (y.seat.push a⁻¹).push_P g (A.land_P _ (by rw [h.pull_seat y.lands]; exact hx))
  rw [← y.center]
  exact Span.mem_inf.mpr ⟨h (x.ring.pocket.le hx),this⟩

lemma reflect (h : Sends a x.R y.R) (g : a ∈ harbor q)
    {f} (hf : f ∈ x.R) : a • f ∈ y.m ↔ f ∈ x.m :=
  ⟨fun k => by
    by_contra n
    have := h.unit (show UnitAt x.R f by silk [x.ring])
    silk [y.ring],
   fun n => h.m g n⟩

end Sends

namespace Page.Point

variable {t : X}

/-- Away from the cusps. -/
def Clear (x : A.Point) : Prop := ∀ r, A.land r = x → ¬ Cusp r.w

lemma Clear.flake (c : x.Clear) {f} (hf : f ∈ A.F)
    (flake : Flake (v q) f) : UnitAt x.R f := by
  refine x.cuts.unit_iff.mpr ⟨flake.ne_zero,hf,fun w hw => ?_⟩
  rcases x.beam_cases hw with ⟨r,e,rfl⟩|⟨s,_,rfl⟩
  · exact flake.horiz _ r.place (c r e)
  exact s.flake flake

lemma Clear.unit (c : x.Clear) (p : BaseParam q t) : UnitAt x.R t :=
  c.flake (p.field A) p.sound

lemma cusp_m {r} (e : A.land r = x)
    (p : BaseParam q t) (h : r.w t < 1) : t ∈ x.m := by
  subst x
  have k := r.core h
  exact (A.land_m _ ((A.land_mem p).mpr (r.ring.pocket.le k))).mpr k

lemma cusp_param (c : ¬ x.Clear) : ∃ t, BaseParam q t ∧ t ∈ x.m := by
  unfold Clear at c
  push Not at c
  obtain ⟨r,e,k⟩ := c
  obtain ⟨t,p,h⟩ := (Passive.cusp_iff (pedestal q) r.place).mp k
  exact ⟨t,p,cusp_m e p h⟩

lemma Clear.motion (h : Sends a x.R y.R) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) : x.Clear ↔ y.Clear := by
  constructor
  · exact fun c r e => (r.cusp a⁻¹).not.mp (c _ (h.pull_seat e))
  intro c
  by_contra n
  obtain ⟨t,p,m⟩ := cusp_param n
  have := c.flake (F (p.field A)) (p.sound.smul a)
  silk [h.m g m,y.ring]

lemma perch (p : BaseParam q t) (ht : t ∈ x.R) :
    Perch (deck (plinth q)) (A.B t) x.R x.m where
  box := A.boxB t
  le := x.chart_le ht
  point := x.ring
  stays := A.staysB p
  roll := A.rollsB _ _
  clear := fun _ => x.den p ht
  match_res _ hf := by
    obtain ⟨_,c,s,k⟩ := x.residue hf
    exact ⟨_, mem_hush.mpr ⟨A.O_B _ (A.snowO c s),fun _ h => Deck.const h _⟩,k⟩

lemma seat_send {r} (g : a ∈ harbor q) (e : E.land r = y)
    (d : A.land (r.push a⁻¹) = x) (p : BaseParam q t) (ht : t ∈ x.R)
    (h : Sends a (A.B t) y.R) :
    Sends a x.R y.R := by
  subst x
  subst y
  refine (perch p ht).extend (Point.ring _) h (fun f hf n m => n ?_)
  apply (A.land_m _ ((A.land _).chart_le ht hf)).mpr
  simpa only [inv_smul_smul] using r.push_P (inv_mem g) (E.land_P _ m)

lemma Clear.chart (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) (p : BaseParam q t) :
    Sends a (A.B t) y.R := by
  have u := c.flake (F (p.field A)) (p.sound.smul a)
  intro f hf
  refine y.cuts.mem.mpr ⟨F (A.B_le _ hf),fun w hw => ?_⟩
  rw [← slide_inv]
  exact (A.mem_B.mp hf).2 _
    ⟨sky_slide hw.1 (inv_mem g),by rw [slide_inv]; exact y.cuts.bound hw u.mem⟩

lemma Clear.sends (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) {r} (e : E.land r = y) :
    Sends a (A.land (r.push a⁻¹)).R y.R := by
  obtain ⟨_,p,t⟩ := (A.land (r.push a⁻¹)).chart
  exact seat_send g e rfl p t (c.chart g F p)

/-- For a motion acting by a power law on vertical residues. We use
the case of the 'same point' on a larger page. -/
lemma Clear.by_power (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F)
    (le : x.R ≤ y.R) {s} (i : y.On s) {j k : ℕ} (hj : j ≠ 0)
    (law : ∀ f ∈ x.R, s.w ((a • f)^j - f^k) < 1) :
    Sends a x.R y.R := by
  obtain ⟨t,p,ht⟩ := x.chart
  have h := c.chart g F p
  refine (perch p ht).extend y.ring h ?_
  intro f hf n
  have fx := x.chart_le ht hf
  have small := y.small_mem i
    (show (a • f)^j - f^k ∈ y.R by silk [y.ring,h hf])
    (law f fx)
  silk [x.ring,y.ring,h hf,f⁻¹,(f⁻¹)^k,inv_pow f k]

end Page.Point

namespace Deck
open Page
variable (d : a ∈ deck (plinth q))
include d

lemma sends (A : Page q) (r : Seat q) :
    Sends a (A.land r).R (A.land (r.push a)).R := by
  obtain ⟨t,p,ht⟩ := r.param
  have u := r.push_D (in_harbor d) ht
  rw [p.quiet d] at u
  exact Point.seat_send (in_harbor d) rfl (by rw [r.pull_push]) p
    ((A.land_mem p).mpr ht)
    (fun _ h => (A.land _).chart_le ((A.land_mem p).mpr u) (A.staysB p d h))

lemma inverse {z : A.Point} (h : Sends a x.R z.R) :
    Sends a⁻¹ z.R x.R := by
  have k := sends (inv_mem d) A z.seat
  rwa [z.lands,h.pull_seat z.lands] at k

lemma sends_some (x : A.Point) : ∃ z : A.Point, Sends a x.R z.R :=
  ⟨_, by simpa only [x.lands] using sends d A x.seat⟩

lemma mem_stop_of (h : Sends a x.R x.R) :
    a ∈ stop (deck (plinth q)) x.R := ⟨d,h,inverse d h⟩

end Deck

namespace Page

open Filter

/-- Motions over the local Galois group are compatible with the page
tower (not necessarily preserving single pages). -/
lemma raise (g : a ∈ harbor q) (A : Page q) :
    ∀ᶠ E : Page q in atTop, Sends a A.F E.F := by
  have p := axis_param q
  obtain ⟨u,fin⟩ := (A.smallB p).fg
  obtain ⟨s,hs,k⟩ := A.toTerrace.small
  have evu : ∀ᶠ E : Page q in atTop, ∀ x ∈ u, a • x ∈ E.F :=
    (eventually_all_finset u).mpr fun _ _ => eventual _ _
  have evs : ∀ᶠ E : Page q in atTop, ∀ c ∈ s, a • constX c ∈ E.F :=
    (eventually_all_finite hs).mpr fun _ _ => eventual _ _
  filter_upwards [evu,evs,eventual q (a • axis q)] with E U S T
  let K := (fiber E.M E.K).comap (companion a)
  let R := subfield K
  have safe : Safe R := safe_subfield _
  have mem {x} : x ∈ R ↔ a • x ∈ E.F := mem_subfield.trans E.mem_F.symm
  have s' : snow q ≤ K.comap constX := by
    obtain ⟨τ,e⟩ := mem_harbor.mp g
    intro c hc
    change a • constX c ∈ fiber E.M E.K
    rw [smul_constX,constX_mem_fiber,← e]
    exact E.snow_le (rise_mem_snow _ _ hc)
  have cst : A.K ≤ K.comap constX := by
    rw [k]
    exact sup_le s' (Subfield.closure_le.mpr fun c h => E.mem_F.mp (S c h))
  have o : A.O ≤ R := by
    intro x hx
    obtain ⟨_,h,rfl⟩ := A.mem_C.mp (A.integers.le hx)
    exact mem_subfield.mpr (cst h)
  have le := (A.boxO.adj_le safe.box).mpr ⟨o,mem.mpr T⟩
  have ul : hull u ≤ R := hull_le.mpr fun x h => mem.mpr (U x h)
  have field : A.F ≤ R := by
    rw [← (A.cutsB p).field, (A.boxB _).frac_le safe]
    silk only [le,ul,safe,fin]
  exact fun _ h => mem.mp (field h)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
