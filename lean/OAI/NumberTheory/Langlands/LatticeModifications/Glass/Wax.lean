module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave.Reprise

/-!
# Passive core: generic face at a pass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

namespace Role

variable {X : Role U r} {b : Audio f C P v} {e : Plays X.A k}
  {n : ℕ} {ray : Distance S I} {h : ℝ}

/-- Passive: *tag* (duration H), *wick* (flat wax at all durations). -/
structure Wax (X : Role U r) (b : Audio f C P v) (N : Plinth r.v k) where
  stone (i : I) (m : Pass N i) : Sb (gen (C i) ((X.aerial b).bundle i))

def Wax.rub (w : Wax X b N) (h : ℝ) : X.Tag b N :=
  fun i m => genTail (v.W i) (v.width i * h) (w.stone i m)

/-- Captures the item coupons individually (through the given horizon). -/
def Wraps (e : Plays X.A k) (s : Tint) (h : ℝ) (n : ℕ)
    (ray : Distance S I)
    (T : X.Tag b N) :=
  ∀ ε > 0, On N U n fun i m =>
    ∀ x ∈ m.band (ray i), ∀ d, Rim r X.A i d →
      gap (X.bead b e s h m x d) (T i m) ≤ ε * (v.width i * X.cent b i)

/-- Core passive agreement. -/
structure Still (w : Wax X b N) (H : ℝ) (n : ℕ)
    (T : X.Tag b N) : Prop where
  stone (h : ℝ) : 0 ≤ h → CoveredRate h n (w.rub h)
  cheap : CoveredRate H n T
  kept : On N U n fun i m => w.rub H i m ≤ T i m
  near : Nearer n T (w.rub H)

/-- Passive law on a ray at a horizon. -/
structure Burns (w : Wax X b N) (e : Plays X.A k) (s : Tint)
    (h : ℝ) (n : ℕ) (ray : Distance S I) : Prop where
  matchPoint : Offered e s h n ray (w.rub h)
  wax : Wraps e s h n ray (w.rub h)

end Role

namespace Cleave

open Role

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {X : Role U r} {s : Cleave X} {b : Audio f C P v}
  {n : ℕ} {ray : Distance S I}
  {T : s.left.Tag b N} {W : s.right.Tag b N} {Z' : X.Tag b N} {H h : ℝ}
  {w : Wax s.right b N}

lemma two_pays {t z u : Tint} (g : s.Round b k t z u)
    (tw : s.Twines H n T W Z') (hh : 0 ≤ H) (le : H ≤ h)
    (cheap : CoveredRate H n T)
    (hx : Earns g.x t h n ray T)
    (hy : Still w H n W) (hz : Burns w g.y z h n ray) :
    Earns g.e u h n ray Z' := by
  have hi := hh.trans le
  refine Earns.via ((tw.cover cheap hy.cheap).stays.above le)
    (twine_stays (cheap.stays.above le) (hy.stone _ hi).stays)
    ?_ (pays g hi hx hz.matchPoint (hy.stone _ hi))
  have he := tw.nearer cheap hy.cheap.stays (hy.stone _ hh).stays hy.near
  intro ε hp
  have ht := cheap.stays
  unfold Stays at ht
  filter_upwards [he ε hp, v.wide h, ht] with i near wide ht m hm
  have he : s.twine h T (w.rub h) i m = s.twine H T (w.rub H) i m :=
    enamel_gen_subdivide _ (mul_nonneg (v.width_pos i).le hh)
      (mul_le_mul_of_nonneg_left le (v.width_pos i).le) wide (ht m hm) _
  rw [he]
  exact near m hm

end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
