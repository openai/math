module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
public import OAI.NumberTheory.Langlands.LatticeModifications.Cased

/-!
# Earnings of the matched point rectangles

Focus on the **actual** placard, not the mask after transfer. Its
recession join is to be the recession join of *actual* coupon cuts.
"Actual" asks for identification of the coupons as-arithmetic-offered
on the sigil words, through leases at this very station. It also asks
that the choices of nodes (from the allowed set; Halo is relative to
a range of nodes `R`) give the same recession join, provided the choices
still include a spun node.

*Upper*:

* Each coupon recorded in finite rank.
* All covered by the recession gift. Also true in any
  window growing to infinity.

*Lower*:

* With any spun node, equality of recession gifts (and similarly
  in any growing window).
* Again with any spun node, `Credentials`: one can apply *any*
  extraction law for the almanac master, at this node. E.g. for
  the lower direction if insisting on compact supports, or on
  genuinely fixed points.

We work with an epoch `E` of the era; route and climate
are specified for the arithmetic offerings. Each coupon can
have its own set of exceptional epochs, but at a good epoch
these are *all* identified when eligible.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open Almanac Anchor Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type} {U : UFrame I}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

section
variable (P : Placard o b T s)

abbrev view (x : l.RootDay a) : Placard o {b with root := x} T s :=
  ⟨P.x,P.z⟩

structure Halo (E : U.Epoch) (r : I → Route I)
    (t : Terrain l (fun _ => a)) (μ : ℝ) (n : Cradle l a) (R : Set (l.RootDay a)) : Prop where
  ordinary : a.Ordinary
  ci : U.CI
  crown : P.Crown U n μ
  support : n.Supports b
  here : b.root ∈ R
  receipts : ∀ᶠ i in U.f, ∀ x ∈ R, (view P x).Registered (E.inn i) (r i) t
  invests (x) : x ∈ R → (view P x).Invests U μ
  upper (x) : x ∈ R → (view P x).gift U ≤ P.gift U
  upperW (x) : x ∈ R → ∀ W, Tendsto W U.f atTop →
    (view P x).giftW U W ≤ P.giftW U W
  lower (m : Cradle l a) : m.ref ∈ R → m.nest.Spun →
    (view P m.ref).gift U = P.gift U ∧ (view P m.ref).Credentials U m μ
  lowerW (m : Cradle l a) : m.ref ∈ R → m.nest.Spun →
    ∀ W, Tendsto W U.f atTop → (view P m.ref).giftW U W = P.giftW U W

end

/-- Arithmetic identification of a unary coupon cut at the epoch
(capsule and lease here at the top reserve as in `Terrain.lease`).
First light and native speed supply uniform tier coverage e.g. for
reads in any macro window. -/
structure Offer (U : UFrame I) (r : Route I) (t : Terrain l (fun _ => a)) (A : Badges) {j}
    (f : Fleck (venues T) j) (x : l.RootDay a)
    (h u : ℝ) (paper : ℝ → ∀ i, o.Cuts S (A.withZoom (r.zoom i))) : Prop where
  ordinary : a.Ordinary
  native : S.clock.Native o.p (a.order false) f.blot.w
  first : f.FirstLight U x
  slots : A.slots = {j}
  valid : (r.land T t).Valid U A
  height : u ∈ Set.Ioo 0 h
  issues : (r.lease o T t A f).Issues U h paper

section
variable {r : Route I} {t : Terrain l (fun _ => a)} {A : Badges} {j : ℕ}
  {f : Fleck (venues T) j} {x : l.RootDay a}
  {h u : ℝ} {paper : ℝ → ∀ i, o.Cuts S (A.withZoom (r.zoom i))}

theorem Offer.jet (g : Offer U r t A f x h u paper) :
    (r.lease o T t A f).job.JetCert U u (paper u) :=
  g.issues.jet g.height

theorem Offer.allows (g : Offer U r t A f x h u paper) :
    ∃ n, ∀ᶠ i in U.f, ∀ z > 0, ∀ P ∈ (r.land T t).spot A f i z,
      (r.land T t).Allows A n i P :=
  Station.allows_spot _ (g.first.cased g.native) g.slots

end

/-- The matched sigil coupon is exactly the stage rectangle of the two
point-cut offers, via an eventual equality of words. -/
structure Matched (P : Placard o b T s) (U : UFrame I) (r : Route I)
    (t : Terrain l (fun _ => a)) (d : b.Plaint (venues T)) : Prop where
  left : Offer U r t r.X (b.left d.port d.c) b.root b.j d.q.1 (P.printX r (b.left d.port d.c))
  right : Offer U r t r.Y (b.right d.port d.c) b.root b.j d.q.2 (P.printZ r (b.right d.port d.c))
  part : Partition b.x b.z r.X r.Y r.A
  rectangle : ∀ᶠ i in U.f, r.shipment i = s i ∧
    (P.printer r t).sale part d i = redirect o S _ (P.sale d i)

theorem matched {P : Placard o b T s} {r : Route I} {t}
    (ord : a.Ordinary) (nat : b.Native) (reg : P.Registered U r t)
    {d : b.Plaint (venues T)} (v : d.Valid U) :
    Matched P U r t d where
  left := ⟨ord,nat,v.reads.left v.nears,reg.part.left,reg.valid.mono reg.part.cat.left,
    v.fits.left,reg.issues.x v.reads v.nears⟩
  right := ⟨ord,nat,v.reads.right reg.same v.nears,reg.part.right,
    reg.valid.mono reg.part.cat.right,v.fits.right,reg.issues.z v.reads v.nears⟩
  part := reg.part
  rectangle := reg.route.mono fun _ hi => ⟨hi,P.receipt_eq r reg.part hi ..⟩

namespace Halo
variable {P : Placard o b T s} {E : U.Epoch} {r : I → Route I}
  {t : Terrain l (fun _ => a)} {μ : ℝ} {n : Cradle l a} {R : Set (l.RootDay a)}
  (h : Halo P E r t μ n R)
include h

/-- Matched point offerings at the actual coupons. -/
theorem offers {x} (hx : x ∈ R)
    {d : Banner.Plaint {b with root := x} (venues T)} (v : d.Valid U) :
    ∀ᶠ i in U.f, Matched (view P x) (E.inn i) (r i) t d := by
  obtain ⟨_,e,hc⟩ := v.nears
  filter_upwards [h.receipts,E.eventually_iff.mp hc] with i p c
  exact matched (P := view P x) h.ordinary h.crown.native (p x hx) ⟨v.reads,v.fits,_,e,c⟩

theorem gift_le_iff {J} (e : J ⊆ R) {m : Cradle l a} (hm : m.ref ∈ J) (sp : m.nest.Spun)
    {k} {Ω} :
    P.gift U Ω ≤ k ↔ ∀ x ∈ J, ∀ d, Banner.Plaint.Good d U Ω → (view P x).coupon U d ≤ k := by
  have := h.ci
  refine ⟨fun le x hx _ g =>
    ((h.invests x (e hx)).upper g).trans ((h.upper x (e hx) _).trans le),fun p => ?_⟩
  rw [← (h.lower m (e hm) sp).1]
  exact (h.invests _ (e hm)).least (p _ hm)

end Halo

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
