module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx

/-!
# Bar traces in an interval
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart


variable (A : K.Chart F) (v : V) (t : ℝ)

abbrev numBase := (A.big.red v A.num).subLat (A.big.base v)
abbrev numBar := (A.numBase v).window ((A.numBase v).down t)

def barQ : A.numBar v t ⟶ₒ F.bar v t :=
  (A.q v).win (A.onto v).sends ((A.onto v).sends.down t)

theorem incl_sends : (A.big.red v A.num).incl.Sends (A.numBase v) (A.big.base v) :=
  fun _ hx => hx

def barIncl : A.numBar v t ⟶ₒ A.big.bar v t :=
  (A.big.red v A.num).incl.win (A.incl_sends v) ((A.incl_sends v).down t)

def barPre (X : (F.bar v t).Cut) : (A.big.bar v t).Cut :=
  (A.barIncl v t).map ((A.barQ v t).comap X)

abbrev atBar (G : K.Face) (x) (hx : x ∈ G.base v) : G.bar v t :=
  (G.base v).cls ((G.base v).down t) ⟨x,hx⟩

theorem mem_barPre (X z) :
    z ∈ A.barPre v t X ↔ ∃ x : (A.big.red v A.num).sub, ∃ hx : x ∈ A.numBase v,
      atBar v t F (A.q v x) ((A.onto v).sends hx) ∈ X ∧ atBar v t A.big x.1 hx = z := by
  rw [barPre, Obj.Hom.mem_map]
  simp only [Obj.Hom.mem_comap, barQ, barIncl]
  constructor
  · rintro ⟨w,hk,e⟩
    obtain ⟨x,rfl⟩ := (A.numBase v).cls_surj _ w
    rw [Tower.Hom.win_cls] at hk e
    exact ⟨x.1,x.2,hk,e⟩
  rintro ⟨x,hx,hk,e⟩
  refine ⟨(A.numBase v).cls _ ⟨x,hx⟩, ?_⟩
  rw [Tower.Hom.win_cls,Tower.Hom.win_cls]
  exact ⟨hk,e⟩

theorem barQ_surjective : Function.Surjective (A.barQ v t) := by
  intro z
  obtain ⟨⟨x,hx⟩,rfl⟩ := (F.base v).cls_surj _ z
  obtain ⟨y,hy,rfl⟩ := (A.onto v).lift _ hx
  exact ⟨(A.numBase v).cls _ ⟨y,hy⟩,Tower.Hom.win_cls ..⟩

theorem barIncl_injective : Function.Injective (A.barIncl v t) := by
  intro z w e
  obtain ⟨x,rfl⟩ := (A.numBase v).cls_surj _ z
  obtain ⟨y,rfl⟩ := (A.numBase v).cls_surj _ w
  rw [barIncl,Tower.Hom.win_cls,Tower.Hom.win_cls,Lat.cls_eq_cls] at e
  rw [Lat.cls_eq_cls,← Tower.Sub.subLat_down]
  exact e

theorem trace_pre (X) : A.big.trace v t (A.pre X) = A.barPre v t (F.trace v t X) := by
  ext z
  rw [A.mem_barPre,Contour.trace,Tower.Sub.mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    let y : (A.big.red v A.num).sub := ⟨x,A.big.red_mono v (A.pre_le X) h⟩
    exact ⟨y,hx,Tower.Sub.mem_cut.mpr ⟨_,(A.match_red v X y).mpr h,rfl⟩,rfl⟩
  rintro ⟨x,hx,h,rfl⟩
  obtain ⟨⟨y,hy⟩,k,e⟩ := Tower.Sub.mem_cut.mp h
  have δ : y - A.q v x ∈ (F.base v).down (max t 0) := by
    rcases le_total t 0 with l | l
    · rw [max_eq_right l,Lat.down_zero]
      exact (F.base v).sub_mem hy ((A.onto v).sends hx)
    · rw [max_eq_left l]
      exact (Lat.cls_eq_cls ..).mp e
  obtain ⟨d,hd,eq⟩ := ((A.onto v).down _).lift _ δ
  have ha := (A.numBase v).add_mem ((A.numBase v).down_le (le_max_right ..) hd) hx
  refine ⟨⟨(d+x).1,ha⟩,(A.match_red v X (d+x)).mp ?_,(Lat.cls_eq_cls ..).mpr ?_⟩
  · rw [map_add,eq,sub_add_cancel]
    exact k
  · change d.1 + x.1 - x.1 ∈ _
    rw [add_sub_cancel_right]
    exact (A.incl_sends v).down t ((A.numBase v).down_anti (le_max_left ..) hd)

private theorem len_pull {C : Stage} {M X Y : C.Obj} {i : M ⟶ₒ X} {p : M ⟶ₒ Y}
    (hi : Function.Injective i) (hp : Function.Surjective p) (U : Y.Cut) :
    len (i.map (p.comap U)) = len U + len (i.map (p.comap ⊥)) := by
  rw [Obj.Hom.len_map_of_injective hi,Obj.Hom.len_map_of_injective hi,
    ← p.rank (p.comap U),Obj.Hom.map_comap_of_surjective hp, Obj.Hom.ker,
    inf_eq_right.mpr (p.comap_mono bot_le)]

theorem len_pre (X) : len (A.pre X) = len X + len (A.pre ⊥) :=
  len_pull A.num.incl_injective A.surj _

theorem len_barPre (X) : len (A.barPre v t X) = len X + len (A.barPre v t ⊥) :=
  len_pull (A.barIncl_injective v t) (A.barQ_surjective v t) _

include A in
theorem rank_red [K.Law] (X) : (F.red v X).rank = len X := by
  have trace (G : K.Face) (Y) : len (G.trace v 1 Y) = (G.red v Y).rank := by
    rw [Contour.trace,Tower.Sub.len_cut_down _ _ zero_le_one,K.unit,one_mul,mul_one]
  have h (Y) : len (A.pre Y) = (F.red v Y).rank + len (A.barPre v 1 ⊥) := by
    rw [← Law.rank_red A.label v,← trace,A.trace_pre,len_barPre,trace]
  have hb := h ⊥
  rw [A.red_bot,Tower.Sub.rank_bot,zero_add] at hb
  exact add_right_cancel ((h X).symm.trans ((A.len_pre X).trans (by rw [hb])))

theorem barPre_mono : Monotone (A.barPre v t) :=
  (A.barIncl v t).map_mono.comp (A.barQ v t).comap_mono

theorem atBar_congr {x y} {hx hy} (e : x = y) : atBar v t F x hx = atBar v t F y hy := by
  cases e
  rfl

theorem barMap_atBar {j : F.loc v ⟶ₜ G.loc v} (s : j.Sends (F.base v) (G.base v))
    (x hx) : F.barMap G s t (atBar v t F x hx) = atBar v t G (j x) (s hx) :=
  Tower.Hom.win_cls ..

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
