module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Funded
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Vetted
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Settled
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Paving
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Manifest
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect

/-!
# Year transport

Applies the paving movement to each cell, using the exact
relation on current coupons between source and target.
Annual license, including strip cost lower bound, follows.

This is a different approach to unary insertion related to
micro:full.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

open Holders Pillar
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}
variable {R : Turret} {f : Frame Ω R} {u : e.O.Sale}
variable {Q : Floor r h e} {paint : Worth.Paint S r} {k : R.Pick}
variable {i : R.Aperture} {A B C : R.Year I → Tokens}

lemma slice_later {m : R.Year I → Marker}
    (late : Annual.Later (wide R r) A B C m) :
    ∀ᶠ t in R.U.f, Annual.Later r (A ∘ Prod.mk t) (B ∘ Prod.mk t) (C ∘ Prod.mk t)
      (m ∘ Prod.mk t) :=
  (Slices.fits late.1).and (R.U.eventually_prod.mp late.2)

namespace Floor

variable {d : Bool} {Y : R.Year I → Tokens} {δ : S.clock.Pigment → ℝ} {b : e.P.O.Fee}
variable {x : Button (R.machine M) Y}

def sliceButton (x : Button (R.machine M) Y) (t : R.T) :
    Button M (Y ∘ Prod.mk t) := fun i => x (t, i)

def Works (Q : Floor r h e) (d) (x : Button (R.machine M) Y) (δ b) :=
  ∀ᶠ t in R.U.f, Q.Agent d (sliceButton x t) δ b

namespace Vetted

variable {allows : Province l → Prop}
variable [PeriodKit] [PrintingKit]
variable (v : Q.Vetted allows) (det : Worth.Detector r Q.D e Q.Z allows)
variable (g : f.Good) (profit : (f.leaf e paint k).Profit Q u)
include v det g profit

/-- The pullback of the receipt at the increased peak price
is equivalent to the source receipt. -/
lemma travel (w : Q.Works d x δ b) {m}
    (o : (Q.annual paint f k u).Post i A m)
    (p : (Q.annual paint f k u).Post i B m)
    (l : Annual.Later (wide R r) A Y B m)
    {a} (ha : e.O.Valid a) (hc : e.O.Valid (a + e.via d b)) :
    let q := Q.annual paint f k u
    let D := q.plate i a
    let E := q.plate i (a + e.via d b)
    q.Incl m (fun y => (action x).push D y (A y) (B y))
      (fun y => E.wr y (B y) (x y).carrier) ∧
    q.Incl m (fun y => (action x).pull E y (A y) (B y))
      (fun y => D.wr y (A y) (x y).carrier) := by
  intro q D E
  obtain ⟨_, ao⟩ := o.mark
  obtain ⟨_, ap⟩ := p.mark
  have hi : 0 < Drift.limitHom _ i := o.ok.1
  have hb := (Eventually.exists w).choose_spec.valid
  have r := v.operating.gates.slack
  have pad := zero_le_one.trans r.pad.le
  have ev := v.paid.eagle
  -- Suffices that at each (almost every) cell we have
  -- both inclusions up to Light, even at pre-display level.
  refine And.imp (settle profit.valid) (settle profit.valid) (eventually_and.mp ?_)
  filter_upwards [(g.tends i).eventually (v.manifest_coupon det hi ha d hb),
    g.small k ev hi hc, g.via k ev hi ha hb d, w,
    Slices.ord pad r.pad r.trim ao, Slices.ord pad r.pad r.trim ap, slice_later l]
    with t F small eq w za zb later
  obtain ⟨_, n⟩ := F (f.spot k t)
  -- Manifest + fee identity + unary agent: transport by stencil.
  obtain ⟨y, z⟩ := v.walk n small eq w za zb later
  let a' := f.current k i a t
  let c' := f.current k i (a + e.via d b) t
  let x' := sliceButton x t
  let A' := A ∘ Prod.mk t
  let B' := B ∘ Prod.mk t
  have src := (v.paid.frames a').wr A' (carriers x')
  have tgt := (v.paid.frames c').wr B' (carriers x')
  let g := payment (mover x') A' B'
  exact ⟨⟨_, _, src.map g, tgt, delivers_iff.mp y⟩, ⟨_, _, tgt.comap g, src, z⟩⟩

lemma pass (w : Q.Works d x δ b) :
    (Q.annual paint f k u).Earns x 0 (e.via d b) ∧
    (Q.annual paint f k u).Detects x 0 (e.via d b) := by
  have d' : (Q.annual paint f k u).Detects x 0 (e.via d b) := by
    intro h A B m o p l a ha hc
    rw [add_zero] at p ⊢
    exact (v.travel det g profit w o p l { ha with } { hc with }).2
  refine ⟨earns_of_both profit.valid profit.usable.sound ?_ ?_ d', d'⟩
  · exact R.U.eventually_prod.mpr (Eventually.mono w fun _ h => v.rank h)
  · intro h A B m o p l a ha hc
    unfold Annual.cost
    rw [add_zero] at p ⊢
    exact (v.travel det g profit w o p l { ha with } { hc with }).1

lemma inherits [CouponKit.{1}] :
    Q.Inherits (f.leaf e paint k) u := by
  intro d Y x δ b w k' g'
  change Q.Works d x δ b at w
  obtain ⟨earns, detects⟩ := v.pass det g profit w
  refine ⟨earns, detects, fun c hc le => ?_⟩
  have good := v.paid.good d
  -- Choose an agent at the increased unary price.
  have step t : ∃ y, Q.Agent d (sliceButton x t) δ b →
      (Q.unary d).annual.Beats (sliceButton x t) y ∧ Q.Agent d y δ c := by
    by_cases h : Q.Agent d (sliceButton x t) δ b
    · obtain ⟨y, z⟩ := h.raise good (PeriodKit.sound good) hc le
      exact ⟨y, fun _ => z⟩
    · exact ⟨sliceButton x t, fun p => (h p).elim⟩
  choose y hy using step
  let z : Button (R.machine M) Y := fun i => y i.1 i.2
  have z' : Q.Works d z δ c := Eventually.mono w fun t h => (hy t h).2
  exact ⟨z, R.U.eventually_prod.mpr (Eventually.mono w fun t h => (hy t h).1),
    v.pass det g profit z'⟩

end Vetted
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
