module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Shoot

/-!
# The two pullbacks agree along a joint link
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

open Job Space

variable {X Y : Job G} {f : X.space ⟶ Y.space}

lemma Job.t_val (e : f ≫ Y.t = X.t) {A} (x : X.space A) :
    Y.param.val (f.app x) = X.param.val x :=
  congrArg (fun g ↦ core.proj G.p _ (g.app x)) e

def pushTouch (e : f ≫ Y.t = X.t) (a : X.param.Touch) : Y.param.Touch where
  A := a.A
  x := f.app a.x
  hx := by rw [Job.t_val e]; exact a.hx
  norm := by rw [Job.t_val e]; exact a.norm

def tug (f : X.space ⟶ Y.space) (e : f ≫ Y.t = X.t) :
    VDiv Y.param →+ VDiv X.param :=
  VDiv.barePull (X.away_of_t Y _ e)

lemma pushTouch_center (e : f ≫ Y.t = X.t) (a : X.param.Touch) :
    (pushTouch e a).center = ptMap f a.center :=
  (ptMap_point f a.x _).symm

lemma tug_val (e : f ≫ Y.t = X.t) (a : X.param.Touch) (D : VDiv Y.param) :
    a.val (tug _ e D) = (pushTouch e a).val D :=
  VDiv.eval_pull _ a.hx (GD.fromDiscrete _ _) (X.away_of_t Y _ e) D

variable [ChartDimAPI G.k]

lemma Job.Clean.good (x : X.Clean) : X.param.Good :=
  ⟨⟨x.charted.reduced, x.dense⟩, x.charted.reduced, x.dense⟩

variable [RowsAPI G.k]

lemma Job.Clean.ext_zero (x : X.Clean) {D : VDiv X.param}
    (h : ∀ a : X.param.Touch, X.param.RootPoint a.center → a.val D = 0) :
    D = 0 := by
  obtain ⟨R,e⟩ := X.param.rows_exact x.charted x.normal x.dense
  have z (i) : (R.row i).val D = 0 := h _ ((e _).mpr ⟨i,rfl⟩)
  exact (R.detect _ fun i => (z i).ge).salient
    (R.detect _ fun i => by rw [map_neg,z,neg_zero]) x.good

variable (normal : ∀ {A B : Space G.k} {i : A ⟶ B}, NormalP B → OpenImm i → NormalP A)
include normal

/-- If a vertical class vanishes at every root through `p`, it vanishes
on a neighborhood of `p`. -/
lemma zero_near (x : X.Clean) {p : X.space.Pt} {D : VDiv X.param}
    (z : ∀ a : X.param.Touch, X.param.RootPoint a.center → a.center ≤ p → a.val D = 0) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ VDiv.onSet V D = 0 := by
  obtain ⟨V,o,pV,h⟩ := open_shrink x.charted p
  let Z : X.Lift := ⟨_, (X.space.onSet V).ι⟩
  have ho : OpenImm Z.map := openImm_onSet o
  have c : Z.job.Clean := by
    refine ⟨x.charted.openImm ho, normal x.normal ho, ?_⟩
    rw [Z.nz]
    exact x.dense.preimage ho.isOpenMap
  refine ⟨V,o,pV,?_⟩
  have e : Z.map ≫ X.t = Z.job.t := rfl
  change tug (X := Z.job) Z.map e D = 0
  apply c.ext_zero
  intro a ha
  rw [tug_val]
  apply z
  all_goals rw [pushTouch_center]
  · exact root_map c.charted ho.isOpenMap Z.nz ha
  · refine h (root_map c.charted ho.isOpenMap Z.nz ha) ?_
    exact (range_ptMap_onSet V).subset ⟨_, rfl⟩

lemma touch_still (x : X.Clean) (a b : X.param.Touch)
    (ha : X.param.RootPoint a.center)
    (h : ∀ ⦃p⦄, X.param.RootPoint p → p ≤ b.center → p = a.center)
    (D : VDiv X.param) : a.val D = b.val D := by
  obtain ⟨n,m,s,hn,o,ha,E⟩ := ha.ratio x.charted x.normal x.dense D
  obtain ⟨t,ot,ht,e⟩ := zero_near normal x (p := b.center)
    (fun c hc hcb => c.val_zero o ((h hc hcb).symm ▸ ha) E)
  exact mul_left_cancel₀ (by positivity) <|
    (a.val_ratio o ha E).trans (b.val_ratio ot ht e).symm

lemma joint_agree {L : Link X} (j : L.Joint) (x : X.Clean) (D : VDiv X.param) :
    tug (X := L.job) L.src rfl D = tug (X := L.job) L.dst j.t D := by
  rw [← sub_eq_zero]
  apply j.toClean.ext_zero
  intro a ha
  rw [map_sub, tug_val, tug_val, sub_eq_zero]
  apply touch_still normal x
  · rw [pushTouch_center]
    exact j.tended ha
  · intro p hp
    rw [pushTouch_center, pushTouch_center]
    exact (j.through ha hp).mp

lemma proveLinkAPI : LinkAPI G where
  agree j x D := joint_agree normal j x D

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
