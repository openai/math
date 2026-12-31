module

public import OAI.NumberTheory.Langlands.LatticeModifications.JogCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

/-! Valid choirs echo in jobs. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {G : EN.Geo K} {Q : Choir R G p}

public theorem Choir.Valid.jobEcho (hq : Q.Valid) : Q.Echo := by
  intro _ _ _ _ _ _ h m z hz
  have := ShellProof.shellAPI
  exact hq.sing_eq m hz h.1 h.2.1 h.2.2

end OAI.NumberTheory.Langlands.LatticeModifications
