module

public import OAI.NumberTheory.ShaFiniteness.Tape.Charts

/-!
# Reading tape windows

`win` maps a digit to an element of the corresponding base window. `probe` reads an
arbitrary section into an arbitrary window of the base lattice.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

abbrev base (v) : (t.vert v).Lat := 0

/-- A tape equipped with charts at vertical places. -/
class HasCharts : Prop where
  exists_charts : Nonempty t.patch.Charts

variable [t.HasCharts]

def charts : t.patch.Charts := Classical.choice HasCharts.exists_charts

variable (v : AllVPlace D.K)

def op (f : D.R) : t.vert v ⟶ₜ t.vert v := t.charts.op v f

theorem op_sends {f : D.R} (hf : f.Good D.n) :
    (t.op v f).Sends (t.base v) (t.base v) :=
  t.charts.sends v hf

theorem put_mem (w x) : t.put v w x ∈ t.base v :=
  t.charts.put_mem v w x

def inlay (w : ℝ) (x : (S.V w).obj) : (t.base v).sg := ⟨t.put v w x, t.put_mem v w x⟩

@[simp] theorem inlay_val (w x) :
    (t.inlay v w x).val = t.put v w x := rfl

theorem put_send {f : D.R} (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') (x) :
    t.put v w' (S.send f w w' x) = t.op v f (t.put v w x) :=
  t.charts.action v hf hw x

theorem put_pow {s} (hs : 0 ≤ s) {w w'} (hw : w + s ≤ w') (x) :
    t.put v w' (S.send (D.pow v.1 s) w w' x) = (t.vert v).roll s (t.put v w x) :=
  t.charts.roll v hs hw x

theorem put_prefix {w w'} (hw : w ≤ w') (x) :
    t.put v w' (S.send 1 w w' x) = t.put v w x := by
  simpa using t.put_pow v le_rfl (by simpa using hw) x

theorem exists_win (d) :
    ∃ f : (S.V d).obj ⟶ₒ (t.base v).window ((t.base v).down d),
      Function.Surjective f ∧ f.ker = (S.spot v.2 d).ker ∧ ∀ w x,
        f (S.low v.1 d w x) = (t.base v).cls ((t.base v).down d) (t.inlay v w x) := by
  rw [show (t.base v).down d = (t.vert v).tail d by
    simpa only [zero_add] using! (Lat.tail_down (T := t.vert v) 0 d)]
  let e := (t.vert v).tailIso 0 d
  let f : (S.V d).obj ⟶ₒ (t.vert v).bar 0 d := t.charts.proj v d
  refine ⟨e.symm.hom.comp f,e.symm.surjective.comp (t.charts.surj v d), ?_, fun w x => ?_⟩
  · rw [← show f.ker = _ from t.charts.ker v d]
    ext x
    rw [Obj.Hom.mem_ker,Obj.Hom.mem_ker,Obj.Hom.comp_apply]
    exact map_eq_zero_iff _ e.symm.injective
  change e.symm (f _) = ((t.vert v).tail 0).cls _ _
  apply e.injective
  rw [Obj.Iso.apply_symm_apply]
  unfold e
  rw [tailIso_cls]
  exact (t.charts.see v d w x).symm

def win (d) := (t.exists_win v d).choose

theorem win_surjective (d) : Function.Surjective (t.win v d) :=
  (t.exists_win v d).choose_spec.1

theorem win_ker (d) : (t.win v d).ker = (S.spot v.2 d).ker :=
  (t.exists_win v d).choose_spec.2.1

theorem len_win_map (d Y) : len ((t.win v d).map Y) = len ((S.spot v.2 d).map Y) := by
  rw [Obj.Hom.len_map,Obj.Hom.len_map,win_ker]

theorem win_eq_win (d x y) :
    t.win v d x = t.win v d y ↔ S.spot v.2 d x = S.spot v.2 d y := by
  rw [← sub_eq_zero,← map_sub,← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,map_sub,sub_eq_zero]

theorem win_low (d w x) :
    t.win v d (S.low v.1 d w x) = (t.base v).cls ((t.base v).down d) (t.inlay v w x) :=
  (t.exists_win v d).choose_spec.2.2 w x

theorem win_eq (d x) :
    t.win v d x = (t.base v).cls ((t.base v).down d) (t.inlay v d x) := by
  simpa using t.win_low v d d x

theorem trim_win {a b} (h : a ≤ b) :
    (Lat.trim le_rfl ((t.base v).down_anti h)).comp (t.win v b) =
      (t.win v a).comp (S.low v.1 a b) := by
  ext x
  rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,win_low,win_eq,Lat.trim_cls]

theorem exists_probe (L : (t.vert v).Lat) (w) :
    ∃ f : (S.V w).obj ⟶ₒ (t.base v).window L,
      ∀ x, f x = (t.base v).cls L (t.inlay v w x) := by
  obtain ⟨d, hd⟩ := ((t.base v).ev_down_le L).exists
  refine ⟨(Lat.trim le_rfl hd).comp ((t.win v d).comp (S.low v.1 d w)), fun x => ?_⟩
  rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,win_low,Lat.trim_cls]

def probe (L : (t.vert v).Lat) (w) := (t.exists_probe v L w).choose

theorem probe_eq (L w x) :
    t.probe v L w x = (t.base v).cls L (t.inlay v w x) :=
  (t.exists_probe v L w).choose_spec x

theorem probe_base (d w) :
    t.probe v ((t.base v).down d) w =
      (t.win v d).comp (S.low v.1 d w) := by
  ext x
  rw [Obj.Hom.comp_apply,win_low,probe_eq]

theorem mem_probe_ker (L w x) : x ∈ (t.probe v L w).ker ↔ t.put v w x ∈ L := by
  rw [Obj.Hom.mem_ker,probe_eq,Lat.cls_eq_zero,inlay_val]

theorem trim_probe {L K} (h : L ≤ K) (w) :
    (Lat.trim le_rfl h).comp (t.probe v L w) = t.probe v K w := by
  ext x
  rw [Obj.Hom.comp_apply,probe_eq,probe_eq,Lat.trim_cls]

/-- Compute action on the base window. -/
theorem op_win {f : D.R} (hf : f.Good D.n) (d) :
    ((t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)).comp (t.win v d) =
      (t.win v d).comp (S.lowAct v.1 d f) := by
  ext x
  rw [Obj.Hom.comp_apply,win_eq,Tower.Hom.win_cls,Obj.Hom.comp_apply,
    S.lowAct_eq _ _ hf le_rfl,Obj.Hom.comp_apply,win_low]
  congr 1
  exact Subtype.ext (t.put_send v hf le_rfl x).symm

theorem probe_prefix (L) {w w'} (hw : w ≤ w') :
    (t.probe v L w').comp (S.send 1 w w') = t.probe v L w := by
  ext x
  rw [Obj.Hom.comp_apply,probe_eq,probe_eq]
  congr 1
  exact Subtype.ext (t.put_prefix v hw x)

end OAI.NumberTheory.ShaFiniteness.Tape
