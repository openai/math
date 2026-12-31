module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field

/-!
# Signature predicate for early detection

Viability includes a test for the terminal behavior already at first level.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG

variable {b n : ℕ} {s : Sig b n}

def Sig.Viable (s : Sig b n) : Prop :=
  s.High ∧ s.index = 0 ∧ (s.score [] (Sig.mid b) = 0 → s.Terminal)

lemma Sig.Terminal.viable (h : s.Terminal) : s.Viable := ⟨h.high,h.1,fun _ => h⟩

lemma Sig.Terminal.minimal (h : s.Terminal) {t : Sig b n} (ht : t.Viable) :
    s ≤ t :=
  h.le ht.1 ht.2.1


lemma Pair.HasSig.viable {p : ℕ} [Fact p.Prime] {D : ℕ}
    {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] {x : Pair p D n K}
    (h : x.HasSig s) (hz : s.index = 0) :
    s.Viable :=
  ⟨h.high, hz, fun he => h.terminal (h.terminal_test hz he)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
