module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Flip
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg

/-! # Flash in a deferred venue -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory DG Lab Probe

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
variable {L : Lab ι} {U : Studio ι} {V : Studio κ} {m : Seal.Mode}
variable {P : U.test.Pencil d s} {Q : V.test.Pencil d t}
variable {A : Mint V.heart} {α : AF U.heart.C V.heart.C}
variable {e : U.seed.Map V.seed}


abbrev deposit (a : V.test.Feasible A.metal.C) :=
  V.test.venue A.metal.price a

abbrev fuel (M : Metal) :=
  Metal.pack UFrame.omega (fun _ => M)

abbrev surge (M : Metal) : M.C ⟶ (fuel M).C :=
  (Metal.bup UFrame.omega (fun _ => M)).diagonal

variable [CanvasLaw] (L Q) (p : Route ι κ)

abbrev iris (a : V.test.Feasible A.metal.C) :=
  Light.defer L (deposit a) p (Q.light A.metal)

variable {L Q p}

variable [PackLaw] [Test.RFLaw]

theorem flash
    (s₀ : RollSlide P Q A α e)
    {a : V.test.Feasible A.metal.C}
    {θ : ((U.stage L).sec m).C ⟶ ((deposit a).defer L p).C}
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post ((deposit a).delay L p).h)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    {b c}
    (v : U.Valid L b) (covers : s.Covers L) (hi : U.High P)
    (r : V.test.Rich c)
    (l : (deposit a).License L p)
    (q : ∀ z, t.route z = p (s.route z))
    (h : A.Good 1) (scale : α.Scales 1)
    (k : (U.stage L).Ticket m (deposit a) p ((V.shadow A).pre e) 1 θ) :
    Light.Shines (iris L Q p a) L s ((deposit a).defer L p).P.price 1 ∧
    Nonempty (Window (W := (deposit a).defer L p) s₀ w x y
      (fuel A.metal) (surge A.metal) (iris L Q p a)) := by
  have m := Q.softly (h := a) _ r
  have j := (m.defer l q h.metal).shines l.staffed.bench
  exact ⟨j, flip s₀ w x y
    (m.delay l q h.metal covers) v covers hi (h.pull_one scale)
    (Metal.pack_good fun _ => h.metal) (h.metal.shows_pack)
    k.shows j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
