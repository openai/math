module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Slide

/-! Lattice valuation. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Lat

variable {L K P Q : T.Lat}

def trim (h : L ≤ P) (k : K ≤ Q) : L.window K ⟶ₒ P.window Q :=
  T.id.win h k

@[simp] theorem trim_cls (h : L ≤ P) (k : K ≤ Q) (x) :
    trim h k (L.cls K x) = P.cls Q ⟨_,h x.property⟩ :=
  T.id.win_cls h k x

theorem trim_inj (h : L ≤ P) (k : K ≤ Q) (e : L ⊓ Q ≤ K) :
    Function.Injective (trim h k) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  rw [Obj.Hom.mem_ker,Cut.mem_bot,trim_cls,cls_eq_zero,cls_eq_zero]
  exact fun hx => e ⟨x.property,hx⟩

theorem trim_surj (h : L ≤ P) (k : K ≤ Q) (e : P ≤ L ⊔ Q) :
    Function.Surjective (trim h k) := by
  intro z
  obtain ⟨x,rfl⟩ := P.cls_surj Q z
  obtain ⟨y,hy,w,hw,he⟩ := mem_sup.mp (e x.property)
  refine ⟨L.cls K ⟨y,hy⟩, ?_⟩
  rw [trim_cls,cls_eq_cls]
  change y - x.val ∈ Q
  rw [← he]
  simpa using Q.neg_mem hw

theorem vol_eq (h : L ≤ P) (k : K ≤ Q) (i : L ⊓ Q ≤ K) (s : P ≤ L ⊔ Q) :
    (L.window K).vol = (P.window Q).vol :=
  Obj.Hom.vol_eq ⟨trim_inj h k i, trim_surj h k s⟩


theorem vol_add (h : K ≤ P) (k : P ≤ L) :
    (L.window P).vol + (P.window K).vol = (L.window K).vol := by
  let f := trim (le_refl L) h
  let g := trim k (le_refl K)
  have hf : f.range = ⊤ :=
    Obj.Hom.range_eq_top.mpr (trim_surj _ _ le_sup_left)
  have hg : Function.Injective g := trim_inj _ _ inf_le_right
  have ker : f.ker = g.range := by
    ext z
    rw [Obj.Hom.mem_range,Obj.Hom.mem_ker]
    constructor
    · obtain ⟨x,rfl⟩ := L.cls_surj K z
      rw [show f = _ from rfl, trim_cls, cls_eq_zero]
      exact fun hx => ⟨P.cls K ⟨_,hx⟩,trim_cls ..⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := P.cls_surj K w
      simp only [g,f,trim_cls,cls_eq_zero]
      exact x.property
  have len := Obj.Hom.len_map_of_injective hg ⊤
  rw [Obj.Hom.map_top,Obj.len_top] at len
  simpa only [Obj.Hom.map_top,hf,top_inf_eq,ker,len,Obj.len_top] using f.rank ⊤

theorem vol_zero (h : L ≤ K) : (L.window K).vol = 0 := by
  have e : (⊤ : (L.window K).Cut) ≤ ⊥ := by
    intro z _
    obtain ⟨x,rfl⟩ := L.cls_surj K z
    exact (L.cls_eq_zero K x).mpr (h x.property)
  rw [Obj.vol,le_bot_iff.mp e,Cut.len_bot]


theorem idx_of_le (h : K ≤ L) :
    L.idx K = (L.window K).vol / M.unit := by rw [idx,vol_zero h,sub_zero]

theorem idx_via (h : P ≤ L) (k : P ≤ K) :
    L.idx K = L.idx P - K.idx P := by
  have hl := vol_add (le_inf h k) inf_le_left
  have hk := vol_add (le_inf h k) inf_le_right
  rw [vol_eq (le_refl L) inf_le_right le_rfl le_sup_left] at hl
  rw [vol_eq (le_refl K) inf_le_left (le_of_eq (inf_comm ..)) le_sup_left] at hk
  rw [idx_of_le h,idx_of_le k,idx, ← hl, ← hk, ← sub_div, add_sub_add_right_eq_sub]

theorem idx_eq (L K : T.Lat) : L.idx K = len L - len K := by
  let P := (L ⊓ K) ⊓ 0
  have lp : P ≤ L := inf_le_left.trans inf_le_left
  have kp : P ≤ K := inf_le_left.trans inf_le_right
  have zp : P ≤ 0 := inf_le_right
  change _ = L.idx 0 - K.idx 0
  rw [idx_via lp kp, idx_via lp zp, idx_via kp zp, sub_sub_sub_cancel_right]

theorem gap_eq_vol' (L K : T.Lat) :
    len L - len (L ⊓ K) = (L.window K).vol / M.unit := by
  rw [← idx_eq, idx_of_le inf_le_left, vol_eq le_rfl inf_le_right le_rfl le_sup_left]


instance : ValLat T.Lat where
  len_mono := fun _ _ h => by
    rw [← sub_nonneg, ← idx_eq, idx_of_le h]
    exact div_nonneg (vol_nonneg _) M.pos.le
  len_val L K := by
    have e := gap_eq_vol' L K
    rw [vol_eq (show L ≤ L ⊔ K from le_sup_left) le_rfl inf_le_right le_rfl,
        ← idx_of_le le_sup_right, idx_eq] at e
    linarith

theorem vol_window (L K : T.Lat) :
    (L.window K).vol = M.unit * gap L K := by
  rw [gap, gap_eq_vol', mul_div_cancel₀ _ M.pos.ne']

instance [H.Strict] : OAI.NumberTheory.HeckeWeil.AR.Strict T.Lat where
  strictMono_len := by
    intro L K lt
    by_contra! h
    have e := idx_of_le lt.le
    rw [idx_eq, le_antisymm h (len_mono lt.le), sub_self] at e
    have ez := (div_eq_zero_iff.mp e.symm).resolve_right M.pos.ne'
    have ee : (⊤ : (K.window L).Cut) = ⊥ := by
      by_contra he
      have p := strictMono_len (lt_top_iff_ne_top.mpr (Ne.symm he))
      rw [Obj.len_top,Cut.len_bot,ez] at p
      exact lt_irrefl _ p
    apply lt.not_ge
    intro x hx
    have hx' : K.cls L ⟨x,hx⟩ ∈ (⊥ : (K.window L).Cut) :=
      ee ▸ Cut.mem_top
    exact (K.cls_eq_zero L _).mp hx'

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
