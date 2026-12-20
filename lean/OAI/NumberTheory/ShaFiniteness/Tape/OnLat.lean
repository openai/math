module

public import OAI.NumberTheory.ShaFiniteness.Tape.Red
public import OAI.NumberTheory.ShaFiniteness.Tape.Loss

/-!
# Local operator action and constrained sections

Operator action respects modified lattices by induction. In particular divisibility
`DivAt` implies a shift estimate by the same amount; to reflect lattice membership
for powers away from their prime we invert on a sufficiently deep window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof
variable [t.HasCharts] (v : AllVPlace D.K) {f : D.R}

def depthOp (hf : f.Good D.n) (d : ℝ) :=
  (t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)

theorem depth_win (hf : f.Good D.n) (d x) :
    t.depthOp v hf d (t.win v d x) = t.win v d (S.lowAct v.1 d f x) :=
  congrArg (fun g => g x) (t.op_win v hf d)

theorem depth_cls (hf : f.Good D.n) (d x) :
    t.depthOp v hf d ((t.base v).cls ((t.base v).down d) x) =
      (t.base v).cls ((t.base v).down d) ⟨_, t.op_sends v hf x.property⟩ :=
  Tower.Hom.win_cls ..

theorem op_sends_down (hf : f.Good D.n) {d} (h : f.DivAt D.n v.2.rep d) :
    (t.op v f).Sends (t.base v) ((t.base v).down d) := by
  intro x hx
  apply ((t.base v).cls_eq_zero _ ⟨_,t.op_sends v hf hx⟩).mp
  rw [← t.depth_cls v hf d ⟨x,hx⟩]
  obtain ⟨y,k⟩ := t.win_surjective v d ((t.base v).cls _ ⟨x,hx⟩)
  rw [← k,depth_win,← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,
    ← Obj.Hom.mul_apply,S.spot_zero _ hf h]
  rfl

variable [t.Register] [t.Low]

theorem sends_lat_down (hf : f.Good D.n) {d}
    (hd : (t.op v f).Sends (t.base v) ((t.base v).down d))
    {B : t.Hist} {F : t.Cut → t.Cut}
    (hB : B.On (fun X => t.Adm X → t.Adm (F X) ∧ (t.act f).map X ≤ F X)) :
    (t.op v f).Sends (t.lat B v) ((t.lat (B.instCut F) v).down d) := by
  classical
  induction B with
  | nil => exact hd
  | cons m B ih =>
    rw [History.instCut_cons,lat_cons,lat_cons,Move.map_v]
    specialize ih hB.tail
    split
    · rw [Move.map_X,Move.map_d,← Sub.move_down]
      exact (t.op_carries v hf hB.head).move _ ih
    · exact ih

theorem sends_lat (hf : f.Good D.n) {B : t.Hist} {F : t.Cut → t.Cut}
    (hB : B.On (fun X => t.Adm X → t.Adm (F X) ∧ (t.act f).map X ≤ F X)) :
    (t.op v f).Sends (t.lat B v) (t.lat (B.instCut F) v) := by
  rw [← Lat.down_zero (t.lat (B.instCut F) v)]
  exact t.sends_lat_down v hf (by rw [Lat.down_zero]; exact t.op_sends v hf) hB

theorem sends_lat_scalar (hf : f.Good D.n) (hsc : f.Scalar) (B : t.Hist) :
    (t.op v f).Sends (t.lat B v) (t.lat B v) := by
  simpa using t.sends_lat v hf (B := B) (F := id)
    (fun _ _ h => ⟨h, stable_scalar hf.rat hsc h⟩)

theorem sends_lat_shift (hf : f.Good D.n) (hsc : f.Scalar) (B : t.Hist) {d}
    (h : f.DivAt D.n v.2.rep d) :
    (t.op v f).Sends (t.lat B v) ((t.lat B v).down d) := by
  simpa using t.sends_lat_down v hf (t.op_sends_down v hf h) (B := B) (F := id)
    (fun _ _ k => ⟨k, stable_scalar hf.rat hsc k⟩)

theorem reflects_pow (B : t.Hist) {q} (hq : v.1 ≠ q) {d} (hd : 0 ≤ d)
    (x : (t.base v).sg)
    (h : t.op v (D.pow q d) x ∈ t.lat B v) :
    x.val ∈ t.lat B v := by
  obtain ⟨e,he⟩ := ((t.base v).ev_down_le (t.lat B v)).exists
  obtain ⟨g,hg,hsc,hg'⟩ := S.low_pow_inverse hq e hd
  have hf := D.good_pow q hd
  have i : Function.LeftInverse (t.depthOp v hg e) (t.depthOp v hf e) := by
    intro z
    obtain ⟨y,rfl⟩ := t.win_surjective v e z
    rw [depth_win,depth_win,← Obj.Hom.mul_apply,← S.lowAct_mul _ _ hg hf,
      hsc.commute _ |>.eq,hg',Obj.Hom.one_apply]
  have k := (i ((t.base v).cls ((t.base v).down e) x)).symm
  rw [depth_cls,depth_cls,Lat.cls_eq_cls] at k
  have hk : x.val - t.op v g (t.op v (D.pow q d) x) ∈ t.lat B v := he k
  simpa using (t.lat B v).add_mem hk (t.sends_lat_scalar v hg hsc B h)

end OAI.NumberTheory.ShaFiniteness.Tape
