module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Spotting
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Lantern
import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Casting
import OAI.NumberTheory.Langlands.Fr.RibbonExact
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.WritesPin

/-!
# Geometry for axial pricing: conclusion
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open FieldSetup

lemma supply [Spotting] [HaveTrajectory] [HaveBridge] [ShellBaseAPI] [Digit.ShellAPI]
    (hF : ∀ p : Nat.Primes, Fr.API p)
    (h : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} (q : l.Quake), q.Ahead) :
    Supply := by
  have := casting hF (fun p => by have := hF p; exact Fr.ribbonAPI p)
  apply supply_of_lit
  intro F _ _ S p l
  refine ⟨l.heights,fun q => ⟨h q,?_⟩⟩
  intro w X c hc gap hg z hz i t J j ht slot e op
  refine ⟨X.Peg i J.depth,Spotting.light X i ht op slot,?_⟩
  intro d hd hp y hy
  rw [e]
  have dp : 0 < d i :=
    lt_of_lt_of_le ((add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hc.1) hg).trans (hz.pos i)) (hd.1 i)
  have dhi : d i < z i + gap := by
    have di : d i ≤ z i + gap/2 := hd.2 i
    linarith
  exact (h q).peg hc hg.le hz (X.antitone_shell hd.1 hy)
    dp dhi (hp i) (hy.2 i) (fun he => he i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
