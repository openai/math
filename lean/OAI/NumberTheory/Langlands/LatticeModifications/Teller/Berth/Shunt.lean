module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-!
# Wage transport across reachable berths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open DG _root_.CategoryTheory PIT Wall Lab

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {I' D' : Type} [AddCommGroup D'] {M' : Machine I'}
    {b : Berth M D P} {c : Berth M' D' P}
    {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds}
    {B : Scene (orthant σ)} {j : B.seed.Map c.B.seeds}
    {n k : ℕ}

variable [BerthLaw] [Price.InitialAPI] [BookLaw] [SealLaw]
    {m m' : Seal.Mode} {t : A.seed.Map B.seed}
    {F : (A.sec m).C ⟶ (B.sec m').C} {r : ℝ} {s : P.dir.desk.Script}

/-- If there's a voyage covering a bare crossing (in fixed counter
and cone), and a self voyage, then the crossing transports wages.
Compare Angle: instead of an auxiliary small common berth,
just start from the source berth. -/
theorem shunt
    (a : A.Ready) (l : (A.sec m).Staffed) (e : (B.sec m').Staffed)
    (f : A.Points m (B.sec m') (.id _) ((B.gen m').pre t) r F)
    (u : b.On n) (v : c.On k)
    (self : b.Voyage b i i (.id _) (.id _))
    (cross : b.Voyage c i j t (.id _))
    (x : (b.passbook A i).Valid m n)
    (y : (c.passbook B j).Valid m' k)
    (g : P.dir.Eligible s) :
    F.collect r ((c.passbook B j).issue m' s) = (b.passbook A i).issue m s := by
  obtain ⟨K,z⟩ := u.serving.opens i
  have d := Direction.Pass.refl P.dir
  have w := (cross.iff_pays z v d a e y g).mpr (self.pays z u d a x g)
  simp only [Desk.Hom.script_id] at w
  have p := e.license d.safe
  have through := (y.tender s).through y.license (y.valid.register.through_old g) e
  exact (f.tender l p through).unique a p through w

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
