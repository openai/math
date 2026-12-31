module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post

/-! # Services for carriage -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}

/-- Renewal viewpoint, with the adjustment of width origin. -/
structure Depot (_ : Passage U (fun _ => R) T) (_ : Kit l m) where
  v : R.Place
  c : I → ℝ
  tall : Tendsto c U.f atTop

namespace Depot

variable {k : Kit l m} (d : Depot a k)

abbrev ground (i) := m.twist false d.v (d.c i)
abbrev mail (w) (f) (i) := J (w + d.c i) f

structure Coach where
  body : I → m.H.Bundle
  core : T.Bundle
  base : Bridge a (Post.bundles d.ground body) core
  slot : ℝ → Profile G → T.Bundle
  pay (w) {f} (hf : l.SlotOK 0 f) :
    Bridge a (Post.bundles (d.mail w f) body) (slot w f)
  q : ∀ i, Cert k (body i)
  err (w) : Tendsto (fun i => (q i).err (w + d.c i)) U.f (𝓝 0)

lemma wide (w) : ∀ᶠ i in U.f, 0 ≤ w + d.c i :=
  (d.tall.eventually (eventually_ge_atTop (-w))).mono (fun _ h => by linarith)

variable {d}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

namespace Coach

variable (X : d.Coach)

def res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) :
    Mor (X.slot w f).obj (X.slot w g).obj :=
  (X.pay w hf).mor (X.pay w hg) (fun i => (X.q i).res _ _ _)

def rad (p : Nat.Primes) (u w) (hf : l.SlotOK 0 f) :
    Mor (X.slot u f).obj (X.slot w f).obj :=
  (X.pay u hf).mor (X.pay w hf) (fun i => (X.q i).rad p _ _ _)

abbrev paper (w) (i) := (X.q i).paper (w + d.c i)

end Coach

structure On (X : Coach d) (w : ℝ) where
  tape : T.Bundle
  bridge : Bridge a (X.paper w) tape

structure Lift (X Y : d.Coach) where
  core : Mor X.core.obj Y.core.obj
  rel : RelSeq X.body Y.body
  lifts : X.base.Lifts Y.base (Post.rel d.ground rel) core

variable {X Y : d.Coach}

namespace Lift

structure Shows (h : Lift X Y) (hf : l.SlotOK 0 f)
    (α : Mor (X.slot w f).obj (Y.slot w f).obj) : Prop where
  lifts : (X.pay w hf).Lifts (Y.pay w hf) (Post.rel (d.mail w f) h.rel) α

end Lift

def On.ev (t : On X w) (hf : l.SlotOK 0 f) :
    Mor t.tape.obj (X.slot w f).obj :=
  t.bridge.mor (X.pay w hf) (fun i => (X.q i).ev _ _)

def On.Lit (t : On X w) : Prop :=
  ∃ (f : Profile G) (hf : l.SlotOK 0 f), (t.ev hf).Monic

def Lift.Plays (h : Lift X Y) (t : On X w) (u : On Y w)
    (β : Mor t.tape.obj u.tape.obj) : Prop :=
  ∀ {f} (hf : l.SlotOK 0 f) (α : Mor (X.slot w f).obj (Y.slot w f).obj),
    h.Shows hf α → t.ev hf ≫ₐ α = β ≫ₐ u.ev hf

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
