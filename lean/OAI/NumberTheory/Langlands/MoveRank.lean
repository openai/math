module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Rank preservation by moves. -/

public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}
variable {S : Store} {A : Active F} (D : Stored S A)
variable {X Y : N}

private theorem rk_wr (A : Active F) (f : Mor (F X) (F Y)) :
    (len C).rk (A.wr f (tUnit N)) = (len C).rk f := by
  have e {X} := F.map_isIso (tRUnit X).hom_isIso
  have k := congrArg (len C).rk (A.wr_unit f)
  rwa [Length.rk_seq_monic _ _ e.monic, Length.rk_epic_seq _ e.epic] at k

theorem Stored.rk_move (m) (a : Mor (F X) (F Y)) :
    (len C).rk (D.move m a) = (len C).rk a := by
  obtain ⟨r, hr, ha⟩ := D.exists_tiny a
  obtain ⟨k, _, _, _, hkr, hk⟩ := S.extend m hr
  rw [← ha hkr]
  obtain ⟨u, _, hu⟩ := D.inner (hr.sup (hr.act m)) hk
  have h := congrArg (len C).rk (hu a).symm
  rwa [← Active.wlIso_hom, ← Active.wlIso_hom,
    Length.rk_epic_seq _ (IsoA.hom_epic _), Length.rk_seq_monic _ _ (IsoA.hom_monic _),
    rk_wr, rk_wr] at h

end OAI.NumberTheory.Langlands
