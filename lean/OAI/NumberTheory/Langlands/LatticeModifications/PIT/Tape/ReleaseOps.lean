module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseTape
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.ReleaseAuth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Release as passive tape -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Tape

theorem release_nat {p q} (f : Tape M p q) :
    (liftCap M f.fire).seq (release M q) = (release M p).seq f :=
  ext fun i => M.release_nat i (f.val i)

theorem clear_release (p) : (release M p).Clear := by
  intro U a
  apply Eventually.of_forall
  intro i _ j
  change (Guard.ofRegion a).accepts i ((M.release i (p i)).at () j)
  unfold Machine.release Mat.at
  apply Guard.accepts_regrade
  exact (M.bench i).s.supports_passive ..

theorem uses_liftCap {a b : ∀ i, M.N i} (f : ∀ i, (M.bench i).Arr (a i) (b i))
    {U : UFrame I} (r : Region M)
    (h : ∀ᶠ i in U.f, (M.bench i).s.Supports (r i) (f i)) : (liftCap M f).Uses U r := by
  filter_upwards [h] with i hi j k
  exact ((Guard.ofRegion_safe _ hi).ofEq
    (x := (Pkt.atom (G := Grade) 0 (a i)).term j)
    (y := (Pkt.atom (G := Grade) 0 (b i)).term k) rfl)

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
