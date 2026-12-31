module

public import OAI.NumberTheory.Langlands.WireSys.Screen
import OAI.NumberTheory.Langlands.RankPP.RankLip
public import OAI.NumberTheory.Langlands.WireSys.Image
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Lift determines the cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

namespace Screen

variable {e : R.Emb S} (N : Screen e) {A : N.base.cat}
variable {B : N.base.cat} {i : Mor B (N.base.wire X)} {q : Mor B A}
  (hi : i.Monic) (hq : q.Epic)
include hi hq

theorem recover (p : N.fieldSys.pred A) :
    N.fieldSys.map q (N.fieldSys.pre i (N.beam (N.lift i q p))) = p := by
  rw [beam_lift]
  have hi' := N.square.scales.exact.map_monic hi
  have hq' := N.square.scales.exact.map_epic hq
  change (N.square.emb.map q).push
    ((N.square.emb.map i).pull ((N.square.emb.map i).push ((N.square.emb.map q).pull p))) = p
  rw [hi'.pull_push, hq'.push_pull]

theorem lift_injective : Function.Injective (N.lift i q) :=
  Function.LeftInverse.injective
    (g := fun x => N.fieldSys.map q (N.fieldSys.pre i (N.beam x))) (N.recover hi hq)

theorem lift_ground (p : N.fieldSys.pred A) :
    e.range.mem (N.lift i q p) ↔ N.rise.range.mem p := by
  constructor
  · rintro ⟨x,hx⟩
    rw [← N.recover hi hq p, ← hx, N.beam_app]
    exact N.rise.range.map q (N.rise.range.pre i ⟨_,rfl⟩)
  · intro h
    obtain ⟨r,hr⟩ := N.rise.range.map i (N.rise.range.pre q h)
    obtain ⟨x,rfl⟩ := N.base.surjective r
    exact ⟨x,N.beam.injective (by rw [beam_app, hr, beam_lift])⟩

theorem continuous_of_lift {α : Type*} [TopologicalSpace α]
    {p : α → N.fieldSys.pred A} (h : Continuous fun t => N.lift i q (p t)) :
    Continuous p := by
  have iso := isometry_iff_dist_eq.mpr (N.beam.dist_app (X := X))
  have c := (N.fieldSys.continuous_map q).comp
    ((N.fieldSys.continuous_pre i).comp (iso.continuous.comp h))
  exact c.congr (fun t => N.recover hi hq (p t))

omit hi hq

theorem liesIn_ground (p : N.fieldSys.pred A) :
    N.LiesIn e.range p ↔ N.rise.range.mem p := by
  obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
  exact ⟨fun h => (N.lift_ground hi hq p).mp (h i q hi hq),
    fun h _ _ _ _ hi hq => (N.lift_ground hi hq p).mpr h⟩

variable {f : S.Emb S} {g : N.fieldSys.Emb N.fieldSys}

theorem lift_emb (h : ∀ {X} (x : S.pred X), N.beam (f x) = g (N.beam x))
    (i : Mor B (N.base.wire X)) (q : Mor B A) (p : N.fieldSys.pred A) :
    N.lift i q (g p) = f (N.lift i q p) :=
  N.beam.injective (by rw [h, beam_lift, beam_lift, g.app_map, g.app_pre])

end Screen
end OAI.NumberTheory.Langlands.WireSys
