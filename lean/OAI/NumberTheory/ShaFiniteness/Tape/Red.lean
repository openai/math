module

public import OAI.NumberTheory.ShaFiniteness.Tape.Win
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.BaseProfile
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.SurjAdd

/-!
# Vertical reductions

The place-images of `read` are a base profile. This constructs the full vertical
subobject `red` and computes rank; operator compatibility follows from digit action,
and exact sums for cheap cuts from the same for `read`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof

variable [t.HasCharts] (v : AllVPlace D.K) {X Y : t.Cut}

private def Displays (X : t.Cut) (U : (t.vert v).Sub) : Prop :=
  ∀ d : ℝ, 0 ≤ d → ∀ x : t.vert v,
    (∃ y ∈ t.base v, y ∈ U ∧ x-y ∈ (t.base v).down d) ↔
    ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ (t.base v).down d

private theorem displays_iff (X) (U) :
    t.Displays v X U ↔ ∀ d : ℝ, 0 ≤ d →
      U.cut (t.base v) ((t.base v).down d) = (t.win v d).map (t.read v.1 d X) := by
  unfold Displays
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  constructor
  · intro h
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz,e⟩ := (h x).mp ⟨_,x.property,hx,by simp⟩
      exact Obj.Hom.mem_map.mpr ⟨z,hz, by
        rw [win_eq]
        exact ((Lat.cls_eq_cls ..).mpr e).symm⟩

    · intro _ hx
      obtain ⟨z,hz,rfl⟩ := Obj.Hom.mem_map.mp hx
      obtain ⟨y,hy,k,e⟩ := (h (t.put v d z)).mpr ⟨z,hz,by simp⟩
      exact Sub.mem_cut.mpr ⟨⟨y,hy⟩,k,by
        rw [win_eq]
        exact ((Lat.cls_eq_cls ..).mpr e).symm⟩
  · intro h x
    constructor
    · rintro ⟨y,hy,ky,e⟩
      obtain ⟨z,hz,l⟩ := Obj.Hom.mem_map.mp
        (h.le (Sub.mem_cut.mpr ⟨⟨y,hy⟩,ky,rfl⟩))
      refine ⟨z,hz,?_⟩
      rw [win_eq] at l
      rw [← sub_add_sub_cancel x y]
      exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)
    · rintro ⟨z,hz,e⟩
      obtain ⟨y,hy,l⟩ := Sub.mem_cut.mp (h.ge ((t.win v d).map_mem hz))
      refine ⟨_,y.property,hy,?_⟩
      rw [win_eq] at l
      rw [← sub_add_sub_cancel x (t.put v d z)]
      exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)

variable [t.Register] [t.Low]

omit [t.HasCharts] in
theorem suffix_read {q d s} (hd : 0 ≤ d) (hs : 0 ≤ s) (h : t.Adm X) :
    (S.send (D.pow q s) d (d+s)).map (t.read q d X) ≤ t.read q (d+s) X := by
  rw [← t.low_read q (d+s) (by linarith) h, ← Obj.Hom.comp_map, ← S.lowAct_pow q hd hs rfl]
  exact t.lowAct_read q _ (D.good_pow q hs) h h
    (stable_scalar (D.good_pow q hs).rat (D.scalar_pow ..) h)

private def baseProfile (h : t.Adm X) : BaseProfile (t.base v) where
  C d := (t.win v d).map (t.read v.1 d X)
  slope := v.2.weight * len X
  len_C hd := by
    rw [len_win_map, t.len_spot_read _ hd h]
    ring
  right le := by rw [← Obj.Hom.comp_map, t.trim_win _ le, Obj.Hom.comp_map, t.low_read _ _ le h]
  suffix_mem {d s} hd hs x hx := by
    obtain ⟨y,hy,e⟩ := Obj.Hom.mem_map.mp hx
    refine Obj.Hom.mem_map.mpr ⟨_, t.suffix_read hd hs h (Obj.Hom.map_mem _ hy), ?_⟩
    rw [win_eq, Lat.cls_eq_cls] at e ⊢
    simpa only [inlay_val,t.put_pow v hs le_rfl,← map_sub, ← Lat.down_down,Lat.roll_mem_down]

theorem cut_red (h : t.Adm X) {d} (hd : 0 ≤ d) :
    (t.red v X).cut (t.base v) ((t.base v).down d) = (t.win v d).map (t.read v.1 d X) := by
  obtain ⟨U,k⟩ := (t.baseProfile v h).exists_sub
  have e : ∃ U, t.Displays v X U := ⟨U,(t.displays_iff ..).mpr fun d _ => k d⟩
  rw [red,ite_eq_left h]
  exact (t.displays_iff ..).mp (Classical.epsilon_spec e) d hd

theorem mem_red (h : t.Adm X) (x : (t.base v).sg) :
    x.val ∈ t.red v X ↔ ∀ d : ℝ, 0 ≤ d →
      (t.base v).cls ((t.base v).down d) x ∈ (t.win v d).map (t.read v.1 d X) := by
  constructor
  · intro hx d hd
    rw [← t.cut_red v h hd]
    exact Sub.mem_cut.mpr ⟨x,hx,rfl⟩
  · intro hx
    refine Rigid.mem_of_cuts (U := (t.red v X).rigid) x (t.base v) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
    exact (t.cut_red v h hd).ge (hx d hd)

theorem put_sat (h : t.Small X) {w x} (hx : x ∈ t.sat X w) : t.put v w x ∈ t.red v X := by
  refine (t.mem_red v h.adm (t.inlay v w x)).mpr fun d hd => ?_
  rw [← win_low]
  exact Obj.Hom.map_mem _ (t.low_sat_le_read _ _ h w (Obj.Hom.map_mem _ hx))

theorem red_mono' (h : t.Adm X) (k : t.Adm Y) (l : X ≤ Y) :
    t.red v X ≤ t.red v Y := by
  intro x hx
  obtain ⟨d,hd⟩ := ((t.base v).ev_mem_down x).exists
  obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp hd
  rw [Sub.roll_mem] at hx ⊢
  refine (t.mem_red v k ⟨y,hy⟩).mpr fun s hs => ?_
  exact Obj.Hom.map_mono _ (t.read_mono' _ _ h k l) ((t.mem_red v h _).mp hx s hs)

theorem op_carries {f : D.R} (hf : f.Good D.n)
    (l : t.Adm X → t.Adm Y ∧ (t.act f).map X ≤ Y) :
    (t.op v f).Carries (t.red v X) (t.red v Y) := by
  by_cases h : t.Adm X
  · intro x hx
    obtain ⟨k,l⟩ := l h
    obtain ⟨a,ha⟩ := ((t.base v).ev_mem_down x).exists
    obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp ha
    rw [Tower.Hom.map_roll,Sub.roll_mem]
    rw [Sub.roll_mem] at hx
    refine (t.mem_red v k ⟨_, t.op_sends v hf hy⟩).mpr fun d hd => ?_
    have m := (t.mem_red v h ⟨y,hy⟩).mp hx d hd
    have m' := ((t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)).map_mem m
    rw [Tower.Hom.win_cls,← Obj.Hom.comp_map,t.op_win v hf, Obj.Hom.comp_map] at m'
    exact Obj.Hom.map_mono _ (t.lowAct_read _ _ hf h k l) m'
  · rw [show t.red v X = ⊥ by rw [red,ite_eq_right h]]
    intro x hx
    rw [Sub.mem_bot] at hx
    rw [hx,map_zero]
    exact Sub.zero_mem _

namespace Proof

scoped instance vertical : t.Vertical where
  vert_rank v := by
    have h := t.len_win_map v 1 ⊤
    rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr (t.win_surjective v 1),Obj.Hom.map_top,
      S.len_spot_range _ zero_le_one] at h
    rw [show len (⊤ : ((t.base v).window ((t.base v).down 1)).Cut) =
      ((t.base v).window ((t.base v).down 1)).vol from rfl, Lat.vol_down _ zero_le_one,
      mul_one] at h
    exact mul_left_cancel₀ v.2.weight_pos.ne' h
  rank_red v X h := by
    have k := (t.red v X).len_cut_down (t.base v) zero_le_one
    rw [t.cut_red v h zero_le_one,len_win_map,t.len_spot_read _ zero_le_one h,mul_one,mul_one] at k
    exact mul_left_cancel₀ v.2.weight_pos.ne' k.symm
  red_mono v _ _ := t.red_mono' v
  red_cheap v X Y hx hy := by
    have h := (t.cheap_sup' hx hy).1.adm
    refine Sub.sg_eq_sup (t.base v) (t.red_mono' v hx.1.adm h le_sup_left)
      (t.red_mono' v hy.1.adm h le_sup_right) ?_
    rw [t.cut_red v h zero_le_one,t.cut_red v hx.1.adm zero_le_one,t.cut_red v hy.1.adm zero_le_one,
      t.read_sup_cheap' _ _ hx hy,Obj.Hom.map_sup]

end Proof
end OAI.NumberTheory.ShaFiniteness.Tape
