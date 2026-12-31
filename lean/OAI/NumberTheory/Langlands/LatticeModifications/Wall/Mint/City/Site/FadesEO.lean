module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Road.Spot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore

/-! # Detection for EO -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [C.Detects] [Node.Dulling R.k]

variable {z : i.Q.Pixel} {x : i.X.K} {P : i.Q.desk.Poly} {n : ℕ}

lemma Site.fadesEO (t : T.Warm) (hx : EO.part n (EO.charge x) = 0)
    (m : (i.spot z).Match (i.Q.value z) n ((i.far z).kPull x) P) :
    Fades i z.set P := by
  obtain ⟨j,⟨f⟩,_,a⟩ := i.high (t i.age)
  obtain ⟨k,⟨g⟩,_,b⟩ := j.high (t j.age)
  apply Ore.fades Flourishes.ore f
  apply Ore.fades Flourishes.ore g
  have d : k.X.Dull n (g.step.kPull (f.step.kPull x)) :=
    Node.Dulling.dull (h:=T.strict f.le) (g:=T.strict g.le) a b hx
  apply Site.detect (d.pull (k.far (g.pixel (f.pixel z))))
  have p := f.focus_match le_rfl m
  rw [← Node.Map.kPull_trans, (f.focus_far _).kPull_eq, Node.Map.kPull_trans] at p
  rw [← Node.Map.kPull_trans, ← (g.focus_far le_rfl).kPull_eq,Node.Map.kPull_trans]
  exact g.focus_match le_rfl p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
