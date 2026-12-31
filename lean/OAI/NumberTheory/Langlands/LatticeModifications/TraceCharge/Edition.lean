module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Front
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Armoire

/-! # Geometric reading at the donor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space Rialto _root_.MeasureTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}

def subject : Locker.Request Q → Subject Q
| .bare _ => none
| .marker z _ _ => some z

variable
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

structure Edition (g : Rise l Unit) : Prop where
  fixed {Q : (g.shape g.base).Center}
      (t : Locker.Request Q) (C : Canvas (l.setting Unit)) (α : State g C)
      {x d} (m : AtFrame l x d) :
    (voice t C α).val (fun _ => d) = (voice t C α).val (fun _ => x)
  silk (Q : (g.shape g.base).Center) :
    ∃ t, Q.a.Silk (l.roster Unit).p (l.roster Unit).k t
  reading {Q : (g.shape g.base).Center}
      (t : Locker.Request Q) (v : t.Valid) (stock : Nonempty t.Package)
      {a : ℕ} {x : (g.shape g.base).Scroll () a}
      {n : ℤ} (hx : x.HasDegree n)
      {e} (he : e ≤ (plan g).dim) :
    ∃ r, Stamp (subject t) x e r ∧
      ∀ (C : Canvas (l.setting Unit)) (u) (d : (l.setting Unit).D),
      let g j := (C.rep j u).val d * r j
      Integrable g (l.roster Unit).toGround.Haar ∧
        (tone t C e (MarkCH.inject C.rep x u)).val d = ∫ j, g j ∂(l.roster Unit).toGround.Haar

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

