module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse

/-!
# Pulse fee test on ordinary credit

For a pulse with year coin factored through a slip. Test the coin on
the **root** (ordinary) and in ordinary contexts. This can work even if
the pulse has limiting width zero; e.g., marked roots from trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} (s : Station I)

variable {p : Lamps M}

variable (p) in
def kick {i : I} {Y : Tokens} (g : EntryCoin M i Y) (A : Tokens) :=
  (p i).eye.map (put M i A Y (A ∪ Y) g)

/-- Pay gap on a coin. -/
def CoinFail (P Q : Plate p) {i : I} {Y : Tokens} (g : EntryCoin M i Y)
    (A : Tokens) : (p i).C :=
  ((kick p g A).push (P.cut i A)).defect (Q.cut i (A ∪ Y))

/-- Mono gap. A pullback condition. -/
def CoinSlack (P P' Q' : Plate p) {i : I} {Y : Tokens} (g : EntryCoin M i Y)
    (A : Tokens) : (p i).C :=
  (P.cut i A ⊓ (kick p g A).pull (Q'.cut i (A ∪ Y))).defect (P'.cut i A)

/-- Pay gap test. -/
def CoinEarn (x : Qty) (P Q : Plate p) {Y} (g : Coins M Y) :=
  ∀ A m, OrdMark s x A m → s.Open A → Fits s A m Y →
    Small s p m (fun i => CoinFail P Q (g i) (A i))

/-- Mono gap test. -/
def CoinMono (x : Qty) (P P' Q' : Plate p) {Y} (g : Coins M Y) :=
  ∀ A m, OrdMark s x A m → s.Open A → Fits s A m Y →
    Small s p m (fun i => CoinSlack P P' Q' (g i) (A i))

variable [AddCommGroup D]

/-- Pulse price test; target worth no more than source. -/
def Duplex.Close (d : Duplex p D) (h : Heading D ι) (y : Qty) (b : D) :=
  ∀ x a, h.live x a → h.live (x+y) (a+b) →
    ∃ r t, t ≤ r ∧ d.Quote s x a r ∧ d.Quote s (x+y) (a+b) t

/-- Sufficient test charging the root coin. -/
structure SingleCheck (d : Duplex p D) (h : Heading D ι)
    (y : Qty) (b : D) {Y} (g : Coins M Y) : Prop where
  raises : d.Raises y b
  close : d.Close s h y b
  earn {x a} : d.zone x a →
    ∀ c, CoinEarn s x (d.cut a c) (d.cut (a+b) c) g
  mono {x a} : h.live x a → h.live (x+y) (a+b) →
    CoinMono s x (d.hi a) (d.lo a) (d.lo (a+b)) g

/-- Pulse paid on its root. -/
def Rooted (o : Office M D) (h : Heading D ι)
    (fee : Entry I D) {Y} (f : Pulse M Y) :=
  0 ≤ fee.width ∧ Allowed s.U s.K s.F Y ∧ s.Open Y ∧ WordTag s Y fee ∧
  ∃ r, Auth s Y r ∧
    ∃ g : Coins M (fun i => (r i).root),
      (∀ᶠ i in s.U.f, f i (o.mask i) = g i ≫ₐ (r i).map (Y i)) ∧
      SingleCheck s o.duo h fee.width fee.yaw g

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
