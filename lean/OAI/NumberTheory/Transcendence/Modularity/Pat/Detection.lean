module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiSymbols
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet

/-!
# Detect residual packet occurrence from symbols

Assembly node.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local

namespace Pat

class Detection : Prop where
  detect {p : Primes} {ρ : Res p} {t : Test (OBar p) GLAd} (ht : t.H ≤ GLAd.Kp (p.val ^ 2))
    (hρ : ρ.Good) (x : t.IX → Ind → kBar p) (hx : x ≠ 0)
    (hs : ∀ i, IsSymbol (x i))
    (hc : (t.map (IsLocalRing.residue _)).AreColumns (raw _ _) x)
    (he : ∀ᶠ q in cofinite, ∀ i,
      GLq.T ((raw (kBar p) (kBar p)).pull (GLAd.single q)) (x i) =
        ρ.toBar.tr (FrobQ q) • x i ∧
      GLq.S ((raw (kBar p) (kBar p)).pull (GLAd.single q)) (x i) = x i) :
    ∃ f : NF 0, Entry.Residual ⟨0,0,f⟩ ρ ∧
      0 < (t.map (oToC p)).mult (Entry.mk 0 0 f).gl

end Pat
end OAI.NumberTheory.Transcendence.Modularity
