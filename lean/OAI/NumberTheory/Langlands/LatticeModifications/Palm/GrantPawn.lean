module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Renew
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Stand activation of a grant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Supply Emission PIT Wall Teller XP Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {R : Roster} {S : Wall.Shape R} {A : Ordnance S} {d : Dial S F}
  (D : ∀ X, Deposit (m.station U F) (x.wide p m) ((A.alcove d).q X))

/-- Width cups at the stand. -/
abbrev shelf : (A.alcove d).Stand (x.scene U F m) :=
  ⟨fun X => (D X).passbook⟩

variable {D} [Law] {t : Narrow x} {a : ℚ} {mode : Seal.Mode}
  {b : x.Buttons} {n : ℕ → ℕ} {adm : Tickets A d}

theorem CanPawn.grant (cp : CanPawn t a D b n adm.active)
    (paid : ((shelf D).bounty mode).Pays (tariff (F.light n)))
    {z}
    (v : BP.Valid mode (railPath F) (t.gadget U F a m z)) :
    Grant mode ((shelf D).bounty mode) (t.gadget U F a m z) (tariff (F.light n)) adm where
  valid := v
  pays := paid
  score s reg u maker r _ _ fee rep cheap := by
    apply cp.score
    intro k
    let A := s.award k
    refine ⟨A.X,A.v,A.w,A.s, ⟨(s.valid k).active, fee k⟩, (s.valid k).sum,
      ?_,⟨_,_,cheap k,le_rfl⟩, ?_, ?_⟩
    · funext Z
      exact s.steady (paid.trusted Z v.staffed) k
    · intro q
      have h := (rep k).other q
      rw [Counter.npoly_zero] at h
      exact h
    · intro _
      have h := (rep k).win
      rw [Counter.npoly_zero] at h
      exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
