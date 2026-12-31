module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Endowment
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace.Marble
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wide

/-! # Batched extension of a plaque calculation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

abbrev shrink (l : S.Scope p) [HaveLocale] (v : S.FanMap) :=
  (l.trace Unit).mean (l.trace_average Unit).toBalanced (v.coin l)

lemma widen_shrink (l : S.Scope p) [HaveLocale] (v : S.FanMap) (u) :
    (Canvas.full _).wider (shrink l v) u = total l v u := by
  have h : (l.ballot Unit) ⁻¹' (v.coin l) = v.panel l := v.diagram_preimage_coin l
  rw [shrink, l.trace_wide_integral _ _ _ (v.clopen_coin _), h]
  rfl

variable {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [HaveLocale]
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [WTProgram (l.roster Unit)]
  {D : Diadem g} {σ : Type} [Finite σ] {d : Wall.Dial (g.shape g.base) σ}
  {V : Lab.Venue (orthant σ)}
  {b : (D.A.alcove d).Bounty V}


lemma Civil.debut (civil : Civil D.A d)
    {T} (h : b.Pays T) (staff : V.Staffed)
    (t : Locker.Request Q) (v : S.FanMap) (r : ℂ)
    (X Y : V.C.Obj)
    (showing :
      ∀ e, e ≤ (plan g).dim → WTProgram.State D.A d () (mid S) e →
      ∀ z, b.income () (mid S) e z X - b.income () (mid S) e z Y =
        r * shrink l v (MarkCH.echo _
          (MarkCH.act _ (Corr.transpose (created t ((plan g).dim - e))) z)))
    (C : Canvas (l.setting Unit)) (α : State g C) :
    endowment b C α X - endowment b C α Y = r * note t v C α := by
  rw [note, ← widen_shrink, voice, map_sum, Finset.mul_sum, endowment,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  exact (civil.tone h staff ..).trace _ _ _ _ _
    (showing e (Finset.mem_Iic.mp he) (civil.state ..)) C (α e)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

