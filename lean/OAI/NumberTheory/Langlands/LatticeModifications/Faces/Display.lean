module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.TwinFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.FacesPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ink
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.Eval
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Face pruning on ordinary and enlarged diagrams

Germs use actual viewer arrows (ordinary case) or the boosted arrows,
before packet actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Faces

open _root_.CategoryTheory DG Enlarge Filter
open PIT Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}
variable (F : Enlarge.Frame P) (b : Boosts P)

abbrev Words (P : Bonus.Port K T) := ∀ᶠ i in P.U.f, ∃ k, (P.M.R i).On k

abbrev gap (x y : F.seed.Obj) := ∀ᶠ i in P.U.f, (F.grain x).w i ⊆ (F.grain y).w i

abbrev boosted : Rule (F.bore b).seed where
  twin := F.Twins
  gap := gap F
  same f g := ∀ᶠ i in P.U.f, (f.shoot i).arr = (g.shoot i).arr
  twins := (Twins.equivalence P.U).comap F.grain
  sameness :=
    ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
      fun h k => (h.and k).mono fun _ a => a.1.trans a.2⟩

abbrev ordinary : Rule F.seed where
  twin := F.Twins
  gap := gap F
  same f g := ∀ᶠ i in P.U.f, (P.v.lamp i).eye.map ((F.shoot f).val i).arr =
    (P.v.lamp i).eye.map ((F.shoot g).val i).arr
  twins := (Twins.equivalence P.U).comap F.grain
  sameness :=
    ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
      fun h k => (h.and k).mono fun _ a => a.1.trans a.2⟩

private lemma total_zero
    {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] (q : ULPlan U C)
    {X Y : ∀ i, (C i).Obj} {f : ∀ i, Mor (X i) (Y i)}
    (h : ∀ᶠ i in U.f, f i = 0) :
    q.totalMap _ _ f = 0 := by
  rw [q.totalMap_congr (g := fun _ => 0) h, ULPlan.totalMap]
  split
  · rw [q.map_zero, Mor.zero_seq, Mor.seq_zero]
  · rfl

private lemma null {b : Boosts P} {x y : Grain P.M.N}
    (f : Enlarge.Edge b x y) (p) (i : I) (h : (f.shoot i).arr = 0) :
    f.stroke p i = 0 := by
  have m : f.mat i = 0 := Mat.ext fun _ _ => Car.ext h
  have e : f.stamped p i = 0 := by
    apply add_left_cancel (a := f.stamped p i)
    rw [add_zero, Enlarge.Edge.stamped, ← Mat.wr_add, ← Mat.wl_add, m, add_zero]
  rw [Enlarge.Edge.stroke, e]
  exact Mat.eval_zero

theorem boosted_display (w : Words P) :
    (boosted F b).Display (F.bore b).roll where
  twin := F.bore_twinned b
  same {x y} f g h p := by
    apply (F.easel b).larger.plan.totalMap_congr
    filter_upwards [h] with i hi
    have m : f.mat i = g.mat i := Mat.ext fun _ _ => Car.ext hi
    change f.stroke p.val.box i = g.stroke p.val.box i
    simp only [Enlarge.Edge.stroke, Enlarge.Edge.stamped, m]
  zero {x y} f h p := by
    apply total_zero (F.easel b).larger.plan
    have ng : ¬ ∀ᶠ i in P.U.f, (F.grain x).w i ⊆ (F.grain y).w i := h
    -- As in PIT.Shoot.Gaps: no grading summand.
    filter_upwards [w, Ultrafilter.eventually_not.mpr ng] with i wi si
    obtain ⟨k,hk⟩ := wi
    have n := hk (deg ((F.grain y).w i) - deg ((F.grain x).w i)) (by
      rintro ⟨_,-,e⟩
      exact si (deg_cat ((eq_sub_iff_add_eq).mp e)).right)
    exact null f _ i
      (((b i).eval.map_isZero ((tLeft _).map_isZero n)).eq_to (f.shoot i).arr)

theorem ordinary_display (w : Words P) (a : F.Abundant) :
    (ordinary F).Display F.studio.roll := by
  let b : Boosts P := fun _ => Boost.id _
  have enter {x y} (f : F.seed.edge x y) (p) :
      F.studio.roll.stroke f p = (F.bore b).roll.stroke (F.enter b f) p := by
    apply F.gesso.plan.totalMap_congr
    exact .of_forall (of_stroke F b f p)
  have d := boosted_display F b w
  refine ⟨F.twinned a, fun f g h p => ?_, fun f h p => ?_⟩
  · rw [enter f, enter g]
    exact d.same (F.enter b f) (F.enter b g) h p
  · rw [enter f]
    exact d.zero _ h p

end OAI.NumberTheory.Langlands.LatticeModifications.Faces
