module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Duplex
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar

/-!
# Keel comparison: interlocking ordinary coupon rates

Compare a vertical fee (VP) at large depth to a horizontal coupon (XP)
inside an ordinary plate. Adjacent VP-images interleave with XP.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open Supply PIT

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Interlocking vertical and horizontal rates at a width. Applied with:
* `v` = VP plate, yaw along a stencil ray.
* `k` = horizontal plate in possibly **larger** aperture than the one used
  for the horizontal counter itself.
* `ε`: stagger size (order increment affording one coupon window).
Note ordinary fees and ordinary marks. -/
structure Interlock
    (s : Station I) (v k : ℚ → Bool → Plate p)
    (x : Qty) (live : ℚ → Prop) (ε : ℚ) : Prop where
  /-- Horizontal fee images occur within vertical coupons. -/
  keep {a} : live a →
    OrdLE s x (k a false) (v a false ⊔ v 0 true)
  /-- Staggered VP coupon maps into horizontal coupon. -/
  enter {a b} : live a → live b → a + ε ≤ b →
    OrdLE s x (v b false) (k a false)
  /-- Staggered VP images inject into ordinary coupon. -/
  embed {a b} : live a → live b → a + ε ≤ b →
    OrdLE s x (v b false ⊓ v 0 true) (v a true)

/-- Simple horizontal or pure-ray duplex. -/
@[instance_reducible]
def along (F : Face) (a : ℚ) (k : ℚ → Bool → Plate p) : Duplex p ℚ where
  zone := XP.Live F a
  cut := k

open Filter
open scoped Topology

/-- Vertical shafts over a horizontal coupon. Used together with ordinary
rate hypotheses on both coupons in the wide aperture. -/
structure Shaft
    (J : UFrame ℕ) (s : Station I)
    (k : ℚ → Bool → Plate p) (v : ℕ → ℚ → Bool → Plate p)
    (a : ℚ) (ε : ℕ → ℚ) : Prop where
  limit : Tendsto ε J.f (𝓝 0)
  nonneg (n) : 0 ≤ ε n
  lock (n x) : Interlock s (v n) k x (XP.Live s.F a x) (ε n)
  /-- Single common low plate (in ordinary terms). -/
  low {x y} (n) : XP.Live s.F a x y →
    OrdLE s x (k y true) (v n 0 true) ∧
    OrdLE s x (v n 0 true) (k y true)
  /-- Continuous horizontal yaw rates. -/
  continuous (x) : ∃ r : ℚ → ℝ, Continuous r ∧
    ∀ y, XP.Live s.F a x y → (along s.F a k).Quote s x y (r y)

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
