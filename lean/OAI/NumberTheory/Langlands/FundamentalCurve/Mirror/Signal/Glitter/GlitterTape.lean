module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Glitter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.SpliceDegree

/-! Ribbon splice through a Glitter. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


omit [Measured C]

namespace Glitter

omit [TorsionLaws] in
lemma send (g : Glitter X Y) (z) {d} (f : Bool → Word d) :
    (g.tile.roll z d 0).has (g.post.transmit z f) := by
  unfold Pennant.transmit
  apply Tape.has_sum
  intro i _
  simp only [← g.hit]
  let w : (raw.track z d 0).Seed := fun r => ⟨(f i r).val, raw.mem_scroll.mpr (by
    rw [raw_q,raw_tw]
    simp [raw])⟩
  exact (g.tile.weave.ok w).comp _

@[instance_reducible] def solo (t : Tile Probe Y) : Mosaic Probe Y where
  ι := Unit
  piece _ := Y
  tile _ := t
  split := (BiproData.single _ _).toOn

set_option backward.isDefEq.respectTransparency.types false in
omit [TorsionLaws] [PhaseLaws] in
lemma weave (t : Tile Probe Y) (z d) :
    (((solo t).ribbon z).tape d 0).Weave (t.act (x:=z) (d:=d) (u:=0)) := by
  let T := (solo t).curve z d 0
  have hl : T ≤ t.roll z d 0 := by
    intro f hf
    have := (solo t).proj hf ()
    change (fun s => aid Y (f s)) ∈ t.roll z d 0 at this
    simpa using! this


  have hr : t.roll z d 0 ≤ T := by
    intro f hf
    refine (solo t).mem_curve.mpr (fun _ => ?_)
    change (fun s => aid Y (f s)) ∈ t.roll z d 0
    simpa using! hf
  refine ⟨fun _ => (t.weave.ok _).mono hr,?_⟩
  obtain ⟨f,hf⟩ := (Tape.le_iff.mp hl).lift
  obtain ⟨_,_,b,a,ha⟩ := (t.weave (x:=z) (d:=d) (u:=0)).all
  exact ⟨_,inferInstance,b,fun j => f ≫ₐ a j,fun i => (congrFun hf i).symm.trans (by
    simp [ha,Mor.seq_sum]; rfl)⟩

lemma splice (g : Glitter X Y) {z : Probe} (h : z.1 + z.2 = 1)
    {d : ℤ} (hd : 2 < d) {T : Tape P X} (ht : g.tile.roll z d 0 ≤ T) :
    T.Splice (((solo g.post.redTile).ribbon z).tape d 0)
      (((solo g.post.greenTile).ribbon z).tape d 0) g.post.enter g.post.leave := by
  refine Tape.Splice.weave (weave ..) (weave ..) ?_ ?_
  · intro w
    obtain ⟨f,hf⟩ := g.post.transmit_lo h w
    rw [← funext hf]
    exact (g.send z f).mono ht
  · intro w
    obtain ⟨f,hf⟩ := g.post.transmit_hi h hd w
    exact ⟨_,(g.send z f).mono ht,hf⟩

end Glitter
end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
