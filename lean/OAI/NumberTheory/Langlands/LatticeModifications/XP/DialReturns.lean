module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine

/-!
# Horizontal returns with variable station gates

Restate the two price-check APIs with a variable setting.
The return proof uses these, specializing them back at 3.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Supply PIT Emission Filter
open scoped Topology

open Podium

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}

/-- Raw entry checks on older side. -/
structure DialSurface (k : ℕ) (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : S.Records) : Prop where
  flat : Flat (stand k m U F) a (Torches.duo t F a m)
  free {z c} : Live F a z c → ∀ h, OrdFree (stand k m U F) z
    ((Torches.duo t F a m).cut c h)
  mints : Mints (stand k m U F) (Torches.punch t m)

variable [Serre.Available.{0}]

/-- Price ratio and Lens-safe calendar match. -/
structure DialAccord (k : ℕ) (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records)
    (p : ℝ) : Prop where
  matched : c.Match m n
  old : Aboard (stand k m U F) (x.lamp m)
  oldLamp (i) : (x i).lamp.Balanced
  new : Aboard (stand k n V F) (y.lamp n)
  newLamp (i) : (y i).lamp.Balanced
  pos : 0 < p
  rate {z A r} : OrdMark (stand k m U F) z A r →
    Tendsto (fun j => (stand k m U F).unit r (b.base j) /
      (stand k n V F).unit (r ∘ b.base) j) V.f (𝓝 p)

lemma Accord.dial {c : Calendar x b y} {F m n p} (h : Accord c F m n p) :
    DialAccord 3 c F m n p := ⟨h.matched, h.old, h.oldLamp, h.new, h.newLamp, h.pos, h.rate⟩

lemma DialAccord.standard {c : Calendar x b y} {F m n p} (h : DialAccord 3 c F m n p) :
    Accord c F m n p := ⟨h.matched, h.old, h.oldLamp, h.new, h.newLamp, h.pos, h.rate⟩

omit [Serre.Available] in
lemma Surface.dial {t : Narrow x} {F a m} (h : Surface t U F a m) :
    DialSurface 3 t U F a m := ⟨h.flat, h.free, h.mints⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
