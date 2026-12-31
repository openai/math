module

public import OAI.NumberTheory.Langlands.ModelLane
public import OAI.NumberTheory.Langlands.StableWire
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Image
import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverApprox
import OAI.NumberTheory.Langlands.WireSys.Extend
import OAI.NumberTheory.Langlands.TFun.Compresses.PromoteMeasured

/-!
# Attainment on intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {S T : WireSys C} {X : C}
  (M : S.Model) (h : UniversalTransverse S.mass)

namespace Model

theorem compresses (h : UniversalTransverse S.mass) :
    M.wire.Compresses S.mass :=
  h.compresses M.len_eq

/-- All spectators (and all input wires) in the interval category. -/
theorem intervals_attained [S.Attained] (h : UniversalTransverse S.mass) :
    (ofCategory M.cat).Attained := by
  have : M.wire.wireSys.Attained :=
    M.read.attained (fun _ p _ => ⟨M.cut p,M.read_cut _⟩)
  exact (M.compresses h).attained M.dense

variable (N : T.Model) {s : WireSquare M.wire N.wire}
  (e : S.Emb T) (sq : s.cut.comp M.cut = N.cut.comp e)

/-- Approximation by cuts in M, after spectator from M, distance to target
cylinder measured in N. -/
def IntervalApprox (s : WireSquare M.wire N.wire) (p : T.pred X) : Prop :=
  s.roof.cut.range.Approx (s.lane (N.cut p))

include sq h in
/-- Explicit characterization of the attainment closure by interval spectators.
No completeness assumption needed. Use with a square lifting e; see liftModel. -/
theorem mem_attain_iff_interval (p : T.pred X) :
    e.range.attain.mem p ↔ M.IntervalApprox N s p := by
  let f := (s.lane.toEmb.comp N.cut).asOver
  let V := s.roof.cut.range
  have eq {Y : C} (q : S.pred Y) : f (e q) = s.roof.cut (M.cut q) :=
    calc
      _ = s.lane ((N.cut.comp e) q) := rfl
      _ = _ := by rw [← sq]; exact s.lane_cut _
  have range_eq : f.comap V = e.range := by
    refine le_antisymm ?_ ?_
    · rintro Y q ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := M.surjective a
      exact ⟨x,f.injective ((eq _).trans ha)⟩
    · rintro Y _ ⟨q,rfl⟩
      exact ⟨_,(eq _).symm⟩
  rw [← range_eq, Sub.mem_attain_iff]
  refine f.approx_comap_iff V (fun A => ?_) ?_ p
  · have H := M.compresses h
    have := H.neBot
    obtain ⟨W,hw,Y,i⟩ :=
      ((batteryFilter.mass _).and (H.iso_some (M.dense A))).exists
    exact ⟨M.wire W,Y,((f.mass_eq W).symm.trans (e.mass_eq W).symm).trans hw,i⟩
  · rintro Y _ ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := M.surjective a
    exact ⟨_,eq x⟩

end Model

end OAI.NumberTheory.Langlands.WireSys
