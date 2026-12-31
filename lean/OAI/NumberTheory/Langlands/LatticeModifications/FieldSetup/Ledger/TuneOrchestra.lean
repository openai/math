module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.ConcertPitch

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

lemma orchestra [HaveRep] [HaveBridge] (l : S.Scope p) : Orchestra l where
  calibrated := calibrated p
  tuned := tuned p
  w := S.rep.split
  refracts k x y := by
    have h (z : DVec S.n S.Emb (FrameC p)ˣ) :
        (fun i => Coil.twist p k (dg z ((l.perm ^ k).symm i))) =
          dg (vfrob (l.perm ^ k) (FF ^ k) z) := by
      funext i
      let u := z ((l.perm ^ k).symm i)
      change Coil.twist p k (gdiag u) = gdiag (fun j => (FF ^ k) (u j))
      simp_rw [Coil.twist, map_gdiag, FF_ft]; rfl
    rw [l.bridge.twist_combine, h, h]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
