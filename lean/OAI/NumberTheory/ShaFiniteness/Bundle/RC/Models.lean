module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull

/-!
# Modeling HX subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M} {X Y Z : H.Obj} {x y z : Tower M}

namespace Heat.Link

variable {l : P.Link X x} {m : P.Link Y y}
  {R : X.Sub} {r : x.Sub} {V : X.Sub} {S : Y.Sub} {s : y.Sub}

namespace Models

theorem sg (h : l.Models R r) (k : Brief V) :
    (l.lat (R ⊔ V)).sg = r.sg ⊓ l.base.sg ⊔ (l.lat V).sg := by
  simpa using h brief_top k

theorem mem (h : l.Models R r) (k : Brief V) {u} (b : u ∈ l.base) (e : u ∈ r) :
    u ∈ l.lat (R ⊔ V) := by
  rw [← Lat.mem_sg,h.sg k]
  exact AddSubgroup.mem_sup_left ⟨e,b⟩

theorem cut (h : l.Models R r) (k : Brief V) :
    (l.lat (R ⊔ V)).cut l.base (l.lat V) = r.cut l.base (l.lat V) := by
  ext
  rw [Lat.mem_cut, Sub.mem_cut]
  constructor
  · rintro ⟨⟨u,b⟩,e,rfl⟩
    change u ∈ _ at e
    rw [← Lat.mem_sg,h.sg k] at e
    obtain ⟨y,⟨r,hy⟩,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp e
    refine ⟨⟨y,hy⟩,r, Eq.symm <| (Lat.cls_eq_cls ..).mpr ?_⟩
    simpa using hz
  · rintro ⟨u,e,rfl⟩
    exact ⟨u,h.mem k u.property e,rfl⟩

theorem base_idx (h : l.Models R r) (k : Brief V) :
    HasSt (read X (R ⊔ V) V) (r.idx l.base (l.lat V)) := by
  have b : Brief (R ⊔ V) := k.mono le_sup_right
  rw [r.idx_of_le (l.lat_le_base k), ← h.cut k, Lat.len_cut,
    inf_eq_right.mpr (l.lat_le_base b), mul_div_cancel_left₀ _ M.pos.ne']
  exact l.lat_st b k


theorem of_all (h : l.Models R r) {u} (t : ∀ W, Brief W → u ∈ l.lat (R ⊔ W)) :
    u ∈ r := by
  apply r.closed
  intro a
  obtain ⟨d,e,hd⟩ := ((l.base.ev_down_le (x.tail a)).and (Filter.eventually_ge_atTop 0)).exists
  have k := brief_rollIm X (HasSt.ofReal G d).bdd
  have m := t _ k
  rw [← Lat.mem_sg,h.sg k,l.base_down hd] at m
  obtain ⟨y,⟨hy,-⟩,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp m
  exact ⟨y,hy,by rw [add_sub_cancel_left]; exact e hz⟩

theorem carries (h : l.Models R r) (g : m.Models S s)
    {f : X ⟶ₕ Y} (p : f.image R ≤ S) : (l.map m f).Carries r s := by
  intro u hu
  obtain ⟨d,k⟩ := (l.base.ev_mem_down u).exists
  obtain ⟨w,b,rfl⟩ := Lat.mem_down.mp k
  rw [Sub.roll_mem] at hu
  rw [Tower.Hom.map_roll, Sub.roll_mem]
  apply g.of_all
  intro W hw
  have j := hw.preimage f
  refine l.sends_lat m f (j.mono (show f.preimage W ≤ R ⊔ _ from le_sup_right))
    (hw.mono le_sup_right) ?_ (h.mem j b hu)
  rw [HX.Hom.image_sup]
  exact sup_le_sup p (HX.Hom.image_le.mpr le_rfl)


theorem mono (h : l.Models R r) {R' r'} (g : l.Models R' r') (e : R ≤ R') : r ≤ r' := by
  have t := h.carries g (f:=HX.Hom.id X)
    (HX.Hom.image_le.mpr (fun _ _ hx => HX.Hom.mem_preimage.mpr (by simpa using e hx)))
  rw [l.map_id] at t
  exact t

theorem unique (h : l.Models R r) {r'} (g : l.Models R r') : r = r' :=
  le_antisymm (h.mono g le_rfl) (g.mono h le_rfl)

end Models

theorem models_bot (l : P.Link X x) : l.Models ⊥ ⊥ := by
  intro U V _ _
  rw [bot_inf_eq,bot_sup_eq]
  change _ = ⊥ ⊓ _ ⊔ _
  simp

theorem models_top (l : P.Link X x) : l.Models ⊤ ⊤ := by
  intro U V h k
  rw [top_inf_eq, l.lat_sup h k]
  change _ = ⊤ ⊓ _ ⊔ _
  rw [top_inf_eq]
  rfl

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
