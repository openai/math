module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Royal

/-!
# Blade score grant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}

/-- Admissible fees on rigs at each depth. -/
abbrev Tickets (A : Ordnance S) (d : Dial S σ) :=
  ℕ+ → ∀ X, ((A.alcove d).q X).E → Prop

/-- Every anthem with one of two reports is paid as long as the chosen
fees are admissible and years uniformly cheap. -/
structure Grant {B : Scene (orthant σ)} {M : Lab (Option σ)}
    (m : Seal.Mode) (p : (A.alcove d).Bounty (B.sec m))
    (X : BP.Gadget B M) (T : Tariff) (adm : Tickets A d) : Prop where
  valid : BP.Valid m (railPath σ) X
  pays : p.Pays T
  score {j} (s : A.Anthem d (orthant σ).unit j)
      (reg : Regalia S.Panel) (u : S.Panel → σ → ℝ) (maker : Prop) (r : ℚ) {t b} :
    (∀ n, adm n (s.award n).X (s.award n).v) →
    (∀ n, (s.award n).Report reg u maker r) →
    (∀ n, (s.award n).Cheap t b (orthant σ).unit) →
    BP.Score m (railPath σ) X (reg.spec u maker r) (T.bill t b)
      (fun Z => s.inspect (p.stamp Z))

theorem Grant.restrict {B : Scene (orthant σ)} {M : Lab (Option σ)}
    {m : Seal.Mode} {p : (A.alcove d).Bounty (B.sec m)}
    {X : BP.Gadget B M} {T : Tariff} {adm adm' : Tickets A d}
    (g : Grant m p X T adm)
    (sub : ∀ n X, (A.alcove d).shelf.Active X → ∀ v, adm' n X v → adm n X v) :
    Grant m p X T adm' where
  valid := g.valid
  pays := g.pays
  score s reg u maker r _ _ fee :=
    g.score s reg u maker r (fun n => sub n _ (s.valid n).active _ (fee n))

def Tickets.active (adm : Tickets A d) : Tickets A d :=
  fun n X v => (A.alcove d).shelf.Active X ∧ adm n X v

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
