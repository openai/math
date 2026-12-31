module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.AG.Cup.Tally
import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild

/-! Wing formula on stages and continuity. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory MeasureTheory Cup

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [API R.k]
  {S : Shape R} [S.BedAPI]
  {X : Space R.k} {H : GD X}

lemma Shape.raw_nil [S.Canvas] {l : ℕ} [NeZero l] {f : X ⟶ S.atlas l}
    (hx : Cup.Stage (S.gd l) H f) (hd : DimLE X (S.overhead l))
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}
    (h : Orchard.Cover b f) (z) :
    (S.rawDegree l).cup.app H f [] z =
      ∑ i, (S.gather f f z ((b i).low l) : ℝ) / R.Haar.real (b i).stabilizer := by
  have d := (S.weight l).valid
  obtain ⟨Y,g,t,e,j,rfl⟩ := Stage.thin_image d.charted hx hd
  have hp := proper_of_factor hx.proper
    (ChartDimAPI.mono (ChartDimAPI.closed_immersion t.closed)) (show j ≫ g = _ from rfl)
  have c : Orchard.Cover b g := ⟨h.toOrchard,e.le.trans h.sub⟩
  have w := (Stand.raw t).whir
  rw [d.laws.nil d hx hd t j rfl,Canvas.mass t c]
  simp only [w.gather_push w.fin hp (Stand.stage hx hd).whir]

namespace Reading

variable [S.WhirAPI] [RiseAPI R]
  {D : Setting R} {O : Layer S} [NeZero O.level] {f : X ⟶ O.sp}

lemma Rated.screen_nil {r : Reading D O} {ν μ} (d : r.Rated ν μ)
    (ho : O.Valid)
    (hx : Cup.Stage O.spAct.gd H f) (hd : DimLE X (S.overhead O.level))
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}
    (h : Orchard.Cover b (f ≫ O.spBase)) (z) :
    μ.cup.app H f [] z =
      ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer := by
  obtain ⟨Y,g,t,e,j,rfl⟩ := Stage.thin_image d.valid.charted hx hd
  have hp := proper_of_factor hx.proper
    (ChartDimAPI.mono (ChartDimAPI.closed_immersion t.closed)) (show j ≫ g = _ from rfl)
  have c : Orchard.Cover b (g ≫ O.spBase) := by
    refine ⟨h.toOrchard,?_⟩
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,eq⟩ := e.le (Set.mem_range_self y)
    apply h.sub
    exact ⟨x,by rw [ptMap_comp,ptMap_comp g,eq]⟩
  have w := (Shape.Stand.screen ho t).whir
  rw [d.valid.laws.nil d.valid hx hd t j rfl,d.orchard h.toOrchard t c.sub]
  simp only [sample_push _ _ w hp (Shape.Stand.screen_stage hx hd).whir]

variable [S.CanopyAPI]

private lemma probe_aux {r : Reading D O} (ho : O.Valid)
    (hd : ∀ ν, D.Balanced ν → r.Rated ν (r.rate ν))
    {ls} {n} {z : ECy X n} {u} {μ} (t : Tally (G := O.spAct.gd) (d := S.overhead O.level) μ H f ls z u) :
    ∃ g, ∀ ν, D.Balanced ν → (r.rate ν).cup.app H f ls z = ν g := by
  induction t with
  | @base X f H t _ z =>
    obtain ⟨_,b,h⟩ := (Shape.Stand.screen_stage t.toStage t.dim).cover
    exact ⟨∑ i, (R.Haar.real (b i).stabilizer)⁻¹ • r.wingSample (b i) f z, fun ν hν => by
      simp only [(hd ν hν).screen_nil ho t.toStage t.dim h,map_sum,map_smul,smul_eq_mul,div_eq_inv_mul]⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    exact ⟨x+y,fun ν hν => by rw [map_add,map_add,hx ν hν,hy ν hν]⟩
  | firstZero => exact ⟨0,by simp [Values.zero]⟩
  | first c _ _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    exact ⟨x+c • y,fun ν hν => by
      rw [Values.add, Values.smul, map_add,map_smul,hx ν hν,hy ν hν]⟩
  | push t _ hj F hF a i =>
    obtain ⟨x,hx⟩ := i
    exact ⟨x,fun ν hν => by
      rw [(hd ν hν).valid.laws.push t.toStage t.dim a.ticket.charted a.ticket.dim
        (.of_closedImm a.ticket.charted t.charted hj) F hF t.port,hx ν hν]⟩
  | cut D t _ hm hj hD F hF a i =>
    obtain ⟨x,hx⟩ := i
    exact ⟨x,fun ν hν => by
      rw [(hd ν hν).valid.laws.cut t.toStage t.dim a.ticket.charted a.ticket.dim hm hj F hF D
        hD.ge (t.port _ List.mem_cons_self) (fun _ h => t.port _ (List.mem_cons_of_mem _ h)),hx ν hν]⟩

lemma probe_of [ECyAPI R.k] {r : Reading D O} (ho : O.Valid)
    (hd : ∀ ν, D.Balanced ν → r.Rated ν (r.rate ν))
    {ls} {n} (t : Ticket O.spAct.gd (S.overhead O.level) n H f ls) (z : ECy X n) :
    ∃ g, ∀ ν, D.Balanced ν → (r.rate ν).cup.app H f ls z = ν g := by
  by_cases h : ∃ ν, D.Balanced ν
  · obtain ⟨ν,hν⟩ := h
    exact probe_aux ho hd ((hd ν hν).valid.tally t z)
  exact ⟨0,fun ν hν => (h ⟨ν,hν⟩).elim⟩

end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
