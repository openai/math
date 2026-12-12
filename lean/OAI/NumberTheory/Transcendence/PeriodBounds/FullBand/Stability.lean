module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay

/-!
# Robustness of full-band computations

Additional specifications for *Arithmetic estimates* §E.8. Credits as in `FullBand.Core`.
A `Proxy` represents a localized point to exponential accuracy
(at fixed k). This is closed under products/comparators/slicing/etc.,
formalizing the exponential accuracy of computing with these circuits.
And proxy replacement computes lengths, distances and defects to o(1),
including mixed defects and both sign tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace StateSpace

variable [Digit]

/-- A sequence of states, one for each n, on the radial ribbon at n. -/
abbrev Reel (A : Arena) (I : Type) := (n : ℕ) → A (Labels (radial (ι := I) n))

variable {A : Arena} {t : Therm} {I : Type} [Finite I]

structure Proxy (x : StateSpace A t I) (p : Reel A I) : Prop where
  localized : x.Localized
  caps (n) : Arena.Caps t.l t.u (p n)
  decay : Bond.Decays (fun n => dist x.val (AmbientSpace.embed t (p n)))

end StateSpace

open StateSpace (Reel)

namespace FullBand

variable [Digit]

class ProxyRules (A : Arena) (t : Therm) (I : Type) [Finite I] : Prop where
  canonical {x : StateSpace A t I} : x.Localized → x.Proxy x.rho

  tensor {J : Type} [Finite J] {x : StateSpace A t I} {y : StateSpace A t J} {p q} :
    x.Proxy p → y.Proxy q → (x.tensor y).Proxy (fun n => (radial n).stitch (p n) (q n))

  reindex {J : Type} [Finite J] {x : StateSpace A t I} {p} :
    x.Proxy p → ∀ e : I ≃ J, (x.reindex e).Proxy (fun n => run ((radial n).relabel e).toEquiv (p n))

  lowOut {x y : StateSpace A t I} {p q} :
    x.Proxy p → y.Proxy q → (x.lowOut y).Proxy (fun n => Arena.lowOut (p n) (q n))

  highOut {x y : StateSpace A t I} {p q} :
    x.Proxy p → y.Proxy q → (x.highOut y).Proxy (fun n => Arena.highOut (p n) (q n))

  gradeQ {J : Type} [Finite J] {x : StateSpace A t (I ⊕ J)} {p} :
    x.Proxy p → x.gradeQ.Proxy (fun n => Arena.gradeQ (radial n).divide.toEquiv (p n))

  gradeK {J : Type} [Finite J] {x : StateSpace A t (I ⊕ J)} {p} :
    x.Proxy p → x.gradeK.Proxy (fun n => Arena.gradeK (radial n).divide.toEquiv (p n))

  shift {x : StateSpace A t I} {p} :
    x.Proxy p → ∀ s, (x.shift s).Proxy (fun n => A.shift (p n) s)

  sliceLow {x : StateSpace A t I} {p} :
    x.Proxy p → ∀ s, (x.sliceLow s).Proxy (fun n => Arena.lowOut (p n) (A.anchor _ s))

  sliceHigh {x : StateSpace A t I} {p} :
    x.Proxy p → ∀ s, (x.sliceHigh s).Proxy (fun n => Arena.highOut (p n) (A.anchor _ s))

  approx {x : StateSpace A t I} {p} :
    x.Proxy p → Bond.Decays (fun n => dist (p n) (x.rho n))

  tendsto_dist {x y : StateSpace A t I} {p q} :
    x.Proxy p → y.Proxy q → Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y))

  tendsto_length {x : StateSpace A t I} {p} :
    x.Proxy p → Tendsto (fun n => (radial n).len t (p n)) atTop (𝓝 x.length)

  tendsto_D {x y : StateSpace A t I} {p q} :
    x.Proxy p → y.Proxy q → ∀ ⦃s : ℝ⦄, 0 ≤ s →
      Tendsto (fun n => Arena.D (A.shift (p n) (-s)) (q n)) atTop (𝓝 (x.Ds s y).toReal)

  tendsto_neg [DecidableEq I] {x y : StateSpace A t I} {p q} :
    x.Proxy p → y.Proxy q →
      Tendsto (fun n => Arena.defect (fun a => -a) (q n) (p n))
        atTop (𝓝 ((x.act (-1)).D y).toReal)

end FullBand

namespace BandFamily

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]

def Proxy (x : BandFamily B t I) {u} (p : Raw (B.deepIn u) (FullLabels I)) :=
  ∀ᶠ i in B.U, (x i).Proxy (fun n => p (i,n))

end BandFamily

namespace FullBand

section

variable [Digit] [Arena.Facts] {α : Type}

class ProxyScale (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  Dshift {x y : BandFamily B t I} {u} {p q : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → y.Proxy q → ∀ ⦃s : ℝ⦄, 0 ≤ s →
      (p.shift (-s)).D q = B.belowIn u (x.Dshift s y)
  D {x y : BandFamily B t I} {u} {p q : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → y.Proxy q → p.D q = B.belowIn u (x.D y)
  sign {x y : BandFamily B t I} {u} {p q : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → y.Proxy q → Raw.defect (fun _ a => -a) q p = B.belowIn u (x.sign.D y)
  length {x y : BandFamily B t I} {u} {p q : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → y.Proxy q → p.length - q.length = B.belowIn u (x.length - y.length)
  sq {x y : BandFamily B t I} {u} {p q : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → y.Proxy q → p.sq q = B.belowIn u (x.sq y)
  live {x : BandFamily B t I} {u} {p : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → (p.Live ↔ x.Live)
  obj {x : BandFamily B t I} {u} {p : Raw (B.deepIn u) (FullLabels I)} :
    x.Proxy p → x.Live → p.obj = (x.fullIn u).obj

end

class DefectSensitivity : Prop where
  defect_lipschitz [Digit] {A : Arena} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) (x x' : A X) (y y' : A Y) :
    |Arena.defect f x y - Arena.defect f x' y'| ≤
      2 * √(width Y) * (dist x x' + dist y y')

class Robust : Prop extends Arena.Facts, DefectSensitivity where
  rules [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm) (I : Type) [Finite I] :
    ProxyRules A t I
  scale [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    ProxyScale B t I

attribute [instance] Robust.rules Robust.scale

end FullBand

namespace Arena
export FullBand.DefectSensitivity (defect_lipschitz)
end Arena

namespace StateSpace.Proxy
export FullBand.ProxyRules (canonical tensor reindex lowOut highOut gradeQ gradeK shift sliceLow sliceHigh
  approx tendsto_dist tendsto_length tendsto_D tendsto_neg)
end StateSpace.Proxy

namespace BandFamily.Proxy
export FullBand.ProxyScale (Dshift D sign length sq live obj)
end BandFamily.Proxy

namespace BandFamily

open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable {I J : Type} [Finite I] [Finite J]
variable {u} {x y : BandFamily B t I} {p q : Raw (B.deepIn u) (FullLabels I)}

lemma Proxy.localized (h : x.Proxy p) : x.Localized :=
  Eventually.mono h fun _ hp => hp.localized

lemma Proxy.caps (h : x.Proxy p) : p.Caps t.l t.u :=
  (u.eventually_both B.U).mpr <| Eventually.mono h fun _ hp => Eventually.of_forall hp.caps

variable [B.VanishingBatch] [FullBand.Robust]

lemma Localized.proxy (h : x.Localized) (u) : x.Proxy (x.fullIn u) :=
  Eventually.mono h fun _ => StateSpace.Proxy.canonical

lemma Proxy.tensor {y : BandFamily B t J} {q : Raw (B.deepIn u) (FullLabels J)}
    (h : x.Proxy p) (g : y.Proxy q) :
    (x.tensor y).Proxy ((p.pack q).run fun i => (fullDivision I J i).toEquiv.symm) :=
  (Eventually.and h g).mono fun _ hs => hs.1.tensor hs.2

lemma Proxy.reindex (h : x.Proxy p) (e : I ≃ J) :
    (x.reindex e).Proxy (p.run fun i => (fullRelabel e i).toEquiv) :=
  Eventually.mono h fun _ hs => hs.reindex e

lemma Proxy.lowOut (h : x.Proxy p) (g : y.Proxy q) : (x.lowOut y).Proxy (p.lowOut q) :=
  (Eventually.and h g).mono fun _ hs => hs.1.lowOut hs.2

lemma Proxy.highOut (h : x.Proxy p) (g : y.Proxy q) : (x.highOut y).Proxy (p.highOut q) :=
  (Eventually.and h g).mono fun _ hs => hs.1.highOut hs.2

lemma Proxy.gradeQ {x : BandFamily B t (I ⊕ J)} {p : Raw (B.deepIn u) (FullLabels (I ⊕ J))}
    (h : x.Proxy p) :
    x.gradeQ.Proxy (p.gradeQ fun i => (fullDivision I J i).toEquiv) :=
  Eventually.mono h fun _ hs => hs.gradeQ

lemma Proxy.gradeK {x : BandFamily B t (I ⊕ J)} {p : Raw (B.deepIn u) (FullLabels (I ⊕ J))}
    (h : x.Proxy p) :
    x.gradeK.Proxy (p.gradeK fun i => (fullDivision I J i).toEquiv) :=
  Eventually.mono h fun _ hs => hs.gradeK

lemma Proxy.shift (h : x.Proxy p) (s) : (x.shift s).Proxy (p.shift s) :=
  Eventually.mono h fun _ hs => hs.shift s

lemma Proxy.sliceLow (h : x.Proxy p) (s) :
    (x.sliceLow s).Proxy (p.lowOut (Raw.anchor _ _ s)) :=
  Eventually.mono h fun _ hs => hs.sliceLow s

lemma Proxy.sliceHigh (h : x.Proxy p) (s) :
    (x.sliceHigh s).Proxy (p.highOut (Raw.anchor _ _ s)) :=
  Eventually.mono h fun _ hs => hs.sliceHigh s

lemma Proxy.shows_iff (h : x.Proxy p) {a} : p.Shows a ↔ (x.fullIn u).Shows a := by
  have h' := h.localized.proxy u
  constructor
  · intro s
    have l := h.live.mp s.live
    exact ⟨h'.live.mpr l, (h.obj l).symm.trans s.eq⟩
  · intro s
    have l := h'.live.mp s.live
    exact ⟨h.live.mpr l, (h.obj l).trans s.eq⟩

end BandFamily
end OAI.NumberTheory.Transcendence.PeriodBounds
