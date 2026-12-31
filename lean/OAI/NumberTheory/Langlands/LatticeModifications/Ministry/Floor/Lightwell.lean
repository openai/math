module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Holding.Bounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Guided

/-!
# Sun rays on an escorted ramp

In both directions the wheel scalar action settles. Indeed,
an exact difference of the *current* coupons by the
sun's constant would not generally hold everywhere, but
erasure does (including in uncharged regions).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}

namespace Floor

open Pillar (addC)

namespace Holding

variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable (a : Q.Holding paint f θ k u)

variable [PrintingKit] {z : Sun M} {x : ℝ}

include a

lemma day {j b Y m} (hx : 0 ≤ x)
    (act : ∀ᶠ i in v.wheel.U.f, ∀ X, z.acts ⟨L,v.mask⟩ i X = (knob h x i).app _)
    (o : (Q.month paint f θ k u).q.Post j Y m)
    (hb : e.O.Valid b) :
    ∀ᶠ t in v.U.f,
      let P := Q.screen (f.current k j b t)
      let D := Q.screen (f.current k j (addC b x) t)
      let A := Y ∘ Prod.mk t
      Settled v.wheel h (m ∘ Prod.mk t)
        (readAt A (z.image ⟨L,v.mask⟩ P)) (readAt A D) ∧
      Settled v.wheel h (m ∘ Prod.mk t)
        (readAt A (z.preimage ⟨L,v.mask⟩ D)) (readAt A P) := by
  have ev := a.paid.eagle
  have hj : 0 < Drift.limitHom _ j := o.ok.1
  filter_upwards [a.paidPost o,a.frame.small k ev hj hb,
    a.frame.small k ev hj (hb.shift ev.usable.sound hx)] with t s b d
  obtain ⟨p,q⟩ := a.operating.scale s b d hx (f.erase k b.nonneg hx)

  let A := Y ∘ Prod.mk t
  refine ⟨p.adjust (act.mono ?_),q.adjust (act.mono ?_)⟩
  · intro i hi
    exact ⟨congrFun (congrArg Mor.push (hi (M.V i (A i))).symm) _,rfl⟩
  · intro i hi
    exact ⟨congrFun (congrArg Mor.pull (hi (M.V i (A i))).symm) _,rfl⟩

lemma sun (hx : 0 ≤ x)
    (act : ∀ᶠ i in v.wheel.U.f, ∀ X, z.acts ⟨L,v.mask⟩ i X = (knob h x i).app _) :
    Arena.Preimage (Q.month paint f θ k u) (v.solar z) (fun _ => x) where
  sends {j Y m} o b hb := by
    have seg := a.day hx act o (b := b) ⟨hb.mem,hb.nonneg⟩
    exact a.settle_st (X := fun y => M.V y.2 (Y y)) (seg.mono fun _ => And.left)
  back {j Y m} o b hb := by
    have seg := a.day hx act o (b := b) ⟨hb.mem,hb.nonneg⟩
    exact a.settle_st (X := fun y => M.V y.2 (Y y)) (seg.mono fun _ => And.right)

end Holding


namespace Guided
variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable {x : Pod B M} {i : v.Ramp x} {π : e.P.O.Prices x.P} {d : Bool} {c : Caller x L}
variable (g : Q.Guided paint f θ k u i π d c)
include g

lemma clears [PrintingKit] {b z kill} (h : c.rays b z kill) :
    Arena.Clears (Q.month paint f θ k u) (i.map.yaw b) (v.solar z) kill := by
  obtain ⟨t,t0,r,w,act⟩ := g.reins.ray h
  have eq : (Q.month paint f θ k u).fee (i.map.yaw b) = fun _ => t := by
    change rate θ _ = _
    rw [g.fee b,r]
    rfl
  refine ⟨⟨t,t0,eq,w⟩,?_⟩
  rw [eq]
  exact g.sun t0 act

end Guided
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
