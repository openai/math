module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura

/-!
Era probe packets for the joint coupon detector.

Fix one joint coupon c and an optional unary toll d which will be
added on the moving west slot. With any tolerance and compact range
of widths we ask for a finite family of rectangular boxes (the
"show"). Each box has a payment p. We ask that:
* Each box lies in a plateau: c ≥ p throughout the product of two
  tubes with fixed strings and labels sweeping archimedean masks.
* Paying p on each box (even after replacing the tube by a deeper
  one with same center) recovers c up to a tolerance, uniformly in
  the annual badges of the widths of interest.
* Likewise paying p + d on each deep box, and d everywhere, recovers
  c + d.

These are asks on joint physical poses, not arithmetic stencils.
They are convenient because they don't require unary bumps nor
invariance under changes of marking.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
open Filter Custodian Worth Supply PIT
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l} {Ω : Worth.Mask S}

structure Wing (u : l.Quake) where
  x : u.String false
  foot : l.geometry.Foot

def Wing.tube {u : l.Quake} (w : Wing u) (t : ℝ) : Set u.Pair :=
  {y | y.label ∈ w.foot.trace ∧
    Tags.String.Box (Tags.depth q _) (fun _ => t) (y.string false) w.x}

structure Box (s : Spire l) where
  left : Wing s.q
  right : Wing s.q
  a : ℝ
  b : ℝ
  p : ℝ

def Box.tube (B : Box s) (t : ℝ) : Set s.Pair :=
  B.left.tube t ×ˢ B.right.tube t

def Pays (L : Finset (Box s)) (h : s.Pair → ℝ) : Prop :=
  ∀ B ∈ L, ∀ y ∈ B.tube B.b, B.p ≤ h y

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}

variable (r : PIT.Station I) (D : Deck r.U) (e : Eagle s Ω)
  (z : Booklet h b s.Pair)

def Show (c d : s.Pair → ℝ) : Prop :=
  ∀ (C : ℝ) {ε : ℝ}, 0 < ε → ∃ L : Finset (Box s),
    (∀ B ∈ L, 0 < B.a ∧ B.a < B.b ∧ ∀ y ∈ B.tube B.a, B.p ≤ c y) ∧
    ∀ f : s.Pair → ℝ, 0 ≤ f → (∃ H, ∀ y, f y ≤ H) → Pays L f →
      ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ‖r.here α.width‖ ≤ C →
        (reg D z i α).gain f (f ⊔ c) ≤ ε ∧
        (reg D z i α).gain (f+d) ((f ⊔ c) + d) ≤ ε

def Stage : Prop :=
  ∀ {j : ℝ}, 0 < j →
  ∀ (f : e.O.Fee), e.O.Valid f →
  ∀ side (g : e.P.O.Fee), e.P.O.Valid g →
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      Show r D z (e.coupon nj.1 a nj.2 f) (e.toll side g)

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
