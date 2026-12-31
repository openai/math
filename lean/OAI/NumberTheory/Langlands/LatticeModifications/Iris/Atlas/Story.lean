module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Atlas.ReadMatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura

/-!
# Reading contact coupons

Desired stencil detections at the endpoints. These will be usable for
any word. Also record nesting at every aperture, and displacement near
the peak at zero toll.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter Worth Custodian PIT
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {r : PIT.Station I}


namespace Atlas

variable (A : Atlas r h) (e : Eagle s Ω) (z : Booklet h A.b s.Pair)
  (safe : Fee s.q.Pair → Prop)

/-- One stencil valid across all words for two endpoints. -/
def Play (f : Fee s.q.Pair) (a b : Fee s.Pair) : Prop :=
  ∃ t : Stencil s.q.Pair, t.Admissible safe ∧
    ∀ {X : Cord A.d} {U} (w : Bobbin X U) (x : r.F → ℝ),
      A.Readable z w x →
      let q := w.arm z A.D.epoch id
      q.Backs t a ∧ q.Detects t f b

structure Story : Prop where
  nest (g : e.P.O.Fee) (hg : e.P.O.Valid g) (c : Mask S)
      {u t T : ℝ} (hu : 0 < u) (ht : 0 < t) (htT : t ≤ T) :
    let a := endpt e false g c u
    A.Match z (a T) (a T ⊔ a t)
  displace {j : ℝ} (hj : 0 < j) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, ∀ c : Mask S,
      A.Match z
        (link s (Ω ⊓ c) ((yaw n : ℝ)*j + b/e.depth n) (e.depth n))
        (e.coupon n c j (fun _ => b))
  pilot {j : ℝ} (hj : 0 < j) :
    ∀ᶠ n in atTop, ∀ c : Mask S,
      let a := link s (Ω ⊓ c) ((yaw n : ℝ)*j) (e.depth n)
      A.Play z safe 0 a a
  deep {u : ℝ} (hu : 0 < u)
      (f g : e.P.O.Fee) (hf : e.P.O.Valid f) (hg : e.P.O.Valid g) :
    ∀ᶠ n in atTop, ∀ c : Mask S,
      A.Play z safe (f ∘ e.P.site s.q)
        (endpt e false g c u (e.depth n)) (endpt e false (f+g) c u (e.depth n))

end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
