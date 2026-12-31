module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Hears.Audition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.RattleActual

/-!
# At exact swaps, rolls hear all matched calls.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Shape.Rattle

variable {R : Roster} [PlateauAPI R] {S : Shape R}
  {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
  {f : r.Flame A} {m n : ℕ}

theorem Roll.hears (p : r.Roll A f.M B m n) (ok : f.Ok) (fair : p.Fair f)
    (ex : r.Exact A.N) (σ : A.D.Stone → B.D.Stone) :
    p.arch.Hears σ (fun y x => y.g = x.g) (r.Responds σ) := by
  rintro _ _ _ _ ⟨F,t,C,D,x,y,d,hc,hd,ag,xy,rfl,rfl⟩ u hp hx
  obtain ⟨z,xz,e,hv⟩ := fair.floats ex x hc ag u ⟨hp,hx⟩
  refine ⟨z.pilot,hv.data,e,fun X => ?_⟩
  change X.M.measure X.r t z.pilot (σ d) = X.M.measure X.r t y.pilot (σ d)
  have eq := tied_unique ag (ok.separated hc) xy xz
  obtain ⟨a,ha,h⟩ := Scene.Framed.pilot_eq_of_strings hd.at_q hd.red_q eq
  rw [← h]
  exact PlateauAPI.invariant X.nice X.loose X.r hd y.pilot ha _

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
