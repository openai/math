module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-!
# XP axis signal

Local signal through the XP live unary pitch. We have a
joint station and a narrow torch, and use one slot set S.

Assuming a backed torch on the unary face and
a salad license, `SignalLaw` asks for:
* eligible unary axis through poses;
* posting for spot comparisons;
* tightness and reflexive ordinary price bounds
  for retaking on inventory rises.

These are all in one station.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}
variable {σ : Theme I} {τ : Theme J}
variable {U : UFrame I} {V : UFrame J}


variable {x : Years K σ}

/-- The unary aperture for this axis (pose pitch before
the additional constraints of joint admissibility). -/
def opening (F : Face) (S : Finset ℕ) (k : ℚ) (q : Qty) (b : ℚ) :=
  XP.Live (F.onSlots S) k (q.onSlots S) b

/-- The XP letter (always use high plate). The torch cut
doesn't take face or fee-velocity parameters. -/
def light (t : XP.Narrow x) (U : UFrame I) (F : Face) (m : σ.Records) :
    Letter (x.harbor U F m) :=
  ⟨fun b => (t.duo F 0 m).hi b⟩



structure Signal (t : XP.Narrow x) (U : UFrame I) (F : Face) (m : σ.Records)
    (S : Finset ℕ) (k : ℚ) : Prop where
  salad : ∃ vol, Salad (m.station U (F.onSlots S)) (x.lamp m) vol
  wealth : Wealth (x.machine m)
  eligible : (light t U F m).axis.Eligible S (opening F S k)
  posts : Posts S (opening F S k) (fun i => (x i).regionSeed) (light t U F m)
  tight (q b) : opening F S k q b →
    let P := (light t U F m).plate b
    Tight (m.station U (F.onSlots S)) (q.onSlots S) (q.onSlots S) P P
  ord (q b) : opening F S k q b →
    let P := (light t U F m).plate b
    OrdLE (m.station U (F.onSlots S)) (q.onSlots S) P P

def SignalLaw : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {I : Type} {σ : Theme I} {x : Years K σ}
    {t : XP.Narrow x} {U : UFrame I} {F : Face} {m : σ.Records}
    {S : Finset ℕ} {k : ℚ} {p : x.Buttons} {s : ℕ → ℕ} {vol},
    t.Backed U (F.onSlots S) k m p s →
    Salad (m.station U (F.onSlots S)) (x.lamp m) vol →
    Signal t U F m S k

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
