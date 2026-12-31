module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# Fixed-tier bite out of the pressure for a patch

The theorem expected is `L.Bite f` under conditions on fleet,
Fit, etc. This file specifies the interface and transports
the estimate to larger tiers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Station

variable (r : Station I l y) (U : UFrame I) (A : Badges)

/-- Sky support at one tier only, allowed & moored. -/
def berth (n : ℕ) : Set (U.Sky (r.poses A)) :=
  U.sees {x | r.Quay A n x.1 x.2}

lemma berth_subset_home (n : ℕ) : r.berth U A n ⊆ r.Home U A :=
  Set.subset_iUnion (fun n => r.berth U A n) n

lemma berth_mono : Monotone (r.berth U A) :=
  fun _ _ h => U.sees_mono fun _ e => Quay.mono e h

lemma isOpen_berth (n : ℕ) : IsOpen (r.berth U A n) :=
  (U.isClopen_sees _).isOpen

end Station

namespace Link.Patch
open Anchor Filter

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} [Serre.Available.{0}]

/-- Parameters realized by a particular bite. -/
def Nibble (L : Patch l) (f : Fleet R p)
    (d δ j ε : ℝ) (Ω : Plaque S) (t a : ℝ) (n : ℕ) : Prop :=
  ∀ {I y} {U : UFrame I} [U.CI] {r : Station I l y} {A} (T : f.Round I)
    (_ : r.Valid U A) (_ : L.Around d δ r A) (h : T.Valid r U A)
    (v : Viewport U) (_ : ∀ i, v.width i = 1),
    let D := r.berth U A n
    (T.cap r A).HasReel h v D L.base L.arm L.w t Ω (j*t) →
    a * (r.s0.sigma A * area Ω * (L.volume j - ε)) ≤
      clip ((T.cap r A).reel h v D L.base L.arm L.w t Ω (j*t)) ⊥ a

def Bite (L : Patch l) (f : Fleet R p) : Prop :=
  ∀ d > 0, ∀ j ∈ Set.Ioo 0 L.aperture, ∀ ε > 0, ∀ u > 0,
  ∀ᶠ Ω in Mask.tiny, ∃ δ > 0, ∃ t ∈ Set.Ioc 0 u, ∃ a > 0, ∃ n, L.Nibble f d δ j ε Ω t a n

variable {f : Fleet R p} {L : Patch l}
  {d δ j ε t a : ℝ} {n : ℕ} {Ω : Plaque S}

/-- Once the envelope supply is known on the home domain,
a bite is usable to lower bound the displacement clip for any
solution (e.g. one covering at a larger tier). -/
lemma Nibble.clip_le {U : UFrame I} [U.CI] {r : Station I l y} {A}
    (w : L.Nibble f d δ j ε Ω t a n)
    (T : f.Round I) (hr : r.Valid U A) (around : L.Around d δ r A) (h : T.Valid r U A)
    (v : Viewport U) (hv : ∀ i, v.width i = 1)
    (rich : ((T.cap r A).book h v).book.surface.Rich (r.Home U A))
    {k} (e : ((T.cap r A).book h v).book.surface.Covers k
      (r.inlet A v (r.berth U A n) L.base L.arm L.w t Ω) (fun _ => j*t)) :
    a * (r.s0.sigma A * area Ω * (L.volume j - ε)) ≤ clip k ⊥ a := by
  have g : (T.cap r A).HasReel h v (r.berth U A n) L.base L.arm L.w t Ω (j*t) :=
    Capsule.hasReel (rich.subset (r.berth_subset_home ..)) (r.isOpen_berth ..)
  exact (w T hr around h v hv g).trans (clip_mono_left (g.forms.le e) _ _)

end Link.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
