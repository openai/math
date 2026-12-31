module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Grant at priced rig fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}

def fares (A : Ordnance S) (d : Dial S σ) (m : Brocade S)
    (c : m.Seal A.D) (U : Set A.D.Stone) : Tickets A d :=
  fun n X v => m.Prices c n U X (((A.alcove d).q X).costs.eCost v)

/-- Tracing (non-maker) credit for any anthem satisfying the reporting
conditions attached to one plaque. -/
theorem Grant.trace {B : Scene (orthant σ)} {M : Lab (Option σ)}
    [SealLaw] [BookLaw] {mode : Seal.Mode} {p : (A.alcove d).Bounty (B.sec mode)}
    {X : BP.Gadget B M} {T : Tariff}
    {m : Brocade S} {c : m.Seal A.D} {U : Set A.D.Stone}
    (g : Grant mode p X T (fares A d m c U)) {j} (s : A.Anthem d (orthant σ).unit j)
    (reg : Regalia S.Panel) (u : S.Panel → σ → ℝ) (r : ℚ)
    (fee : ∀ n, m.Prices c n U (s.award n).X (s.award n).fee)
    (win : ∀ n, ((s.award n).Q).desk.Formula (s.award n).s [(s.award n).v]
        (r • (s.award n).Q.npoly reg u 0)) :
    ∃ k, BP.Credit mode (railPath σ) X none k
      (fun Z => s.inspect (p.stamp Z) - r * reg.width u ((B.sec mode).P.χ Z)) := by
  obtain ⟨_,_,_,cheap⟩ := s.uniform
  exact (g.score s reg u False r fee (fun n => ⟨win n, False.elim⟩) cheap).trace
    g.valid.ready g.valid.staffed g.valid.license

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
