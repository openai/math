module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Debut
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception

/-! # Debut at a flare -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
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

omit [HaveLocale] [ChowBM (l.roster Unit).k] in
lemma half (j : (g.shape g.base).Flare) : j.m = mid S := by
  have h := j.dim
  rw [g.dim, Fintype.card_unit, mul_one] at h
  exact ((congrArg (· / 2) h).trans (by omega)).symm

lemma Civil.gala (civil : Civil D.A d)
    {T} (h : b.Pays T) (staff : V.Staffed)
    (t : Locker.Request Q) (v : S.FanMap)
    (X Y : V.C.Obj)
    (j : (g.shape g.base).Flare)
    (made : j.made = created t)
    (r : ℝ) (y : ℚ)
    (showing :
      ∀ e, e ≤ j.base.profile.dim → WTProgram.State D.A d j.base.i j.m e →
      ∀ z, b.income j.base.i j.m e z X - b.income j.base.i j.m e z Y =
        ribbon j r y * shrink l v (MarkCH.echo _
          (MarkCH.act _ (Corr.transpose (j.made (j.base.profile.dim - e))) z)))
    (C : Canvas (l.setting Unit)) (α : State g C) :
    endowment b C α X - endowment b C α Y = ribbon j r y * note t v C α := by
  rw [half j, made] at showing
  exact civil.debut h staff t v _ X Y showing C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

