module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plash
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stage

/-!
# Horizontal return API

* Peeling to obtain stretching on bare lamps.
* Transfer of pledges backwards across a docked calendar.
* Transfer of prices likewise on old marker kits.

For AH-era horizontal activation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Filter
open scoped Topology

/-- Peeling on balanced lamps, only at stations trimming by spare roles
and peeling by batch strikes. -/
def Peeling : Prop :=
  ∀ {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
    {b d : ℕ} {punch : Brand M} {a : ℚ} {D : Duplex p ℚ},
    Aboard s p → (∀ i, (p i).Balanced) → s.pad = 0 →
    s.trim = RoleSpare s.U → s.starts = (fun i => (s.K i).Struck s.F b) →
    0 < a → (∃ j, s.F.slots = {j}) → Pledge s b punch d a D →
    ∀ {w c}, Live s.F a w c → ∀ {y}, s.F.White y → w ≤ y → ∀ k,
      Stage s w y (D.cut c k) (D.cut c k)

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}

/-- Raw entry checks on older side. -/
structure Surface (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : S.Records) : Prop where
  flat : Flat (m.station U F) a (Torches.duo t F a m)
  free {z c} : Live F a z c → ∀ k, OrdFree (m.station U F) z
    ((Torches.duo t F a m).cut c k)
  mints : Mints (m.station U F) (Torches.punch t m)

variable [Serre.Available.{0}]

/-- Price ratio and Lens-safe calendar match. -/
structure Accord (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records)
    (p : ℝ) : Prop where
  matched : c.Match m n
  old : Aboard (m.station U F) (x.lamp m)
  oldLamp (i) : (x i).lamp.Balanced
  new : Aboard (n.station V F) (y.lamp n)
  newLamp (i) : (y i).lamp.Balanced
  pos : 0 < p
  rate {z A r} : OrdMark (m.station U F) z A r →
    Tendsto (fun j => (m.station U F).unit r (b.base j) /
      (n.station V F).unit (r ∘ b.base) j) V.f (𝓝 p)


/-- Matching ordinary plates. Stable under lattice operations. -/
def Shore (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records)
    (P : Plate (x.lamp m)) (Q : Plate (y.lamp n)) :=
  ∀ᶠ i in U.f, ∀ ok,
    let f := (c.day i).foot (m i) n ok
    ∀ A ⊆ (m.kit i).tokens, A.Fits F → A.Plain →
      (f.lens.clasp (f.grade.v (deg A))).Tints (P.cut i A) (fun j => Q.cut j A)

def Returns : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
    {c : Calendar x b y} {F m n p}, Accord c F m n p →
    (∀ {a d} {t : Narrow x} {u : Narrow y},
      Surface t U F a m → Twinkles c F t u m n → Plashes c F t u m n →
      Pledge (n.station V F) 3 (Torches.punch u n) d a (Torches.duo u F a n) →
      Pledge (m.station U F) 3 (Torches.punch t m) d a (Torches.duo t F a m)) ∧
    (∀ {P Q P' Q' z l}, Shore c F m n P P' → Shore c F m n Q Q' →
      (∀ A r, OrdMark (n.station V F) z A r →
        Tendsto (plateQuote (n.station V F) P' Q' A r) V.f (𝓝 l)) →
      ∀ A r, OrdMark (m.station U F) z A r →
        Tendsto (plateQuote (m.station U F) P Q A r) U.f (𝓝 (l / p)))

end OAI.NumberTheory.Langlands.LatticeModifications.XP
