module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Shift
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Quot

/-!
# Subobject indices

Subobject index between lattices is index between their restrictions.
In particular it is a cocycle, and measures translations in terms of subobject
rank. Compatibility with sub and quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Tower

open Stage Obj OAI.NumberTheory.HeckeWeil.AR
variable {H : Stage} {M : H.Motion} {T : Tower M}

namespace Lat

@[simp] theorem idx_self (L : T.Lat) : L.idx L = 0 := by rw [idx_eq, sub_self]

theorem idx_add (L K N : T.Lat) : L.idx K + K.idx N = L.idx N := by
  simp only [idx_eq, sub_add_sub_cancel]

theorem idx_comm (L K : T.Lat) : L.idx K = -K.idx L := by rw [idx_eq, idx_eq, neg_sub]

end Lat

namespace Sub

variable (U : T.Sub)

def inclWin (L K : T.Lat) :
    (U.subLat L).window (U.subLat K) ⟶ₒ L.window K :=
  U.incl.win (fun _ h => h) (fun _ h => h)

@[simp] theorem inclWin_cls (L K) (x) :
    U.inclWin L K ((U.subLat L).cls (U.subLat K) x) =
      L.cls K ⟨U.incl x,x.property⟩ :=
  U.incl.win_cls _ _ x

theorem inclWin_injective (L K) : Function.Injective (U.inclWin L K) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := (U.subLat L).cls_surj (U.subLat K) z
  simp

theorem range_inclWin (L K) : (U.inclWin L K).range = U.cut L K := by
  ext z
  rw [Obj.Hom.mem_range, mem_cut]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := (U.subLat L).cls_surj (U.subLat K) z
    rw [inclWin_cls]
    exact ⟨_,x.val.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,U.inclWin_cls L K ⟨⟨x,hx⟩,x.property⟩⟩

theorem len_cut (L K) :
    len (U.cut L K) = ((U.subLat L).window (U.subLat K)).vol := by
  rw [← range_inclWin, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (U.inclWin_injective ..), len_top]

theorem idx_subLat (L K) : (U.subLat L).idx (U.subLat K) = U.idx L K := by
  rw [Lat.idx, idx, len_cut, len_cut]

theorem idx_add (L K N) : U.idx L K + U.idx K N = U.idx L N := by
  simp only [← idx_subLat, Lat.idx_add]

@[simp] theorem idx_self (L) : U.idx L L = 0 := by rw [← idx_subLat, Lat.idx_self]

theorem idx_comm (L K) : U.idx L K = -U.idx K L := by
  rw [← idx_subLat, ← idx_subLat, Lat.idx_comm]

theorem subLat_mono : Monotone U.subLat :=
  fun _ _ h _ hx => h hx

theorem idx_of_le {L K} (h : K ≤ L) : U.idx L K = len (U.cut L K) / M.unit := by
  rw [← idx_subLat, Lat.idx_of_le (U.subLat_mono h), len_cut]

theorem idx_nonneg {L K} (h : K ≤ L) : 0 ≤ U.idx L K := by
  rw [idx_of_le U h]
  exact div_nonneg (Cut.len_nonneg _) M.pos.le


theorem idx_mono_left {L K} (h : K ≤ L) (N) : U.idx K N ≤ U.idx L N := by
  rw [← U.idx_add L K]
  exact le_add_of_nonneg_left (U.idx_nonneg h)

theorem idx_anti_right (N) {L K} (h : K ≤ L) : U.idx N L ≤ U.idx N K := by
  rw [← U.idx_add N L K]
  exact le_add_of_nonneg_right (U.idx_nonneg h)

theorem cut_mono {U V : T.Sub} (h : U ≤ V) (L K) : U.cut L K ≤ V.cut L K := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨x,h hx,rfl⟩

theorem idx_mono {U V : T.Sub} (h : U ≤ V) {L K} (hk : K ≤ L) :
    U.idx L K ≤ V.idx L K := by
  rw [idx_of_le U hk, idx_of_le V hk]
  exact div_le_div_of_nonneg_right (len_mono (cut_mono h L K)) M.pos.le

theorem idx_le_gap (L K) : U.idx L K ≤ gap L K := by
  have h := sub_le_self (len (U.cut L K)) (U.cut K L).len_nonneg
  rw [idx, div_le_iff₀ M.pos, mul_comm, ← Lat.vol_window]
  exact h.trans (U.cut L K).len_le_vol

theorem rank_nonneg : 0 ≤ U.rank := U.sub.rank_nonneg

theorem subLat_down (L : T.Lat) (s) : U.subLat (L.down s) = (U.subLat L).down s := by
  ext x
  obtain ⟨x,rfl⟩ := (U.sub.roll s).surjective x
  simp


theorem idx_down (L : T.Lat) (s) : U.idx L (L.down s) = U.rank * s := by
  rw [← idx_subLat, subLat_down, Lat.idx_eq, Lat.len_down, sub_sub_cancel, rank]

theorem len_cut_down (L : T.Lat) {s} (hs : 0 ≤ s) :
    len (U.cut L (L.down s)) = M.unit * (U.rank * s) := by
  rw [← U.idx_down L s, U.idx_of_le (L.down_le hs), mul_div_cancel₀ _ M.pos.ne']

theorem len_piece {a b} (hab : a ≤ b) :
    len (U.piece a b) = M.unit * (U.rank * (b-a)) := by
  rw [rank, ← vol_bar hab]
  exact (Cut.vol_sub _).symm

theorem rank_eq_idx (L : T.Lat) : U.rank = U.idx L (L.down 1) := by rw [idx_down, mul_one]

theorem rank_mono : Monotone (rank (T := T)) := by
  intro U V h
  rw [U.rank_eq_idx 0, V.rank_eq_idx 0]
  exact idx_mono h (Lat.down_le 0 zero_le_one)

theorem eq_of_rank [H.Strict] {U V : T.Sub} (h : U ≤ V) (hr : V.rank ≤ U.rank) :
    U = V := by
  have e : U.rank = V.rank := le_antisymm (rank_mono h) hr
  apply le_antisymm h
  intro x hx
  apply U.closed
  intro b
  obtain ⟨a,hxa⟩ := T.cover x
  have le : U.piece a (max a b) ≤ V.piece a (max a b) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_piece.mp hz
    exact mem_piece.mpr ⟨y,h hy,rfl⟩

  have he := eq_of_len_eq le (by rw [U.len_piece (le_max_left ..),
    V.len_piece (le_max_left ..), e])
  have hm : T.see a (max a b) ⟨x,hxa⟩ ∈ U.piece a (max a b) := he.symm ▸
    mem_piece.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_piece.mp hm
  exact ⟨y,hy,T.anti (le_max_right ..) ((T.see_eq_see ..).mp hy'.symm)⟩

@[simp] theorem cut_top (L K : T.Lat) : (⊤ : T.Sub).cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  exact mem_cut.mpr ⟨x,trivial,rfl⟩

@[simp] theorem cut_bot (L K : T.Lat) : (⊥ : T.Sub).cut L K = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
  rw [Cut.mem_bot, Lat.cls_eq_zero, mem_bot.mp hx]
  exact K.zero_mem

@[simp] theorem idx_top (L K : T.Lat) : (⊤ : T.Sub).idx L K = L.idx K := by
  rw [idx, Lat.idx, cut_top, cut_top, len_top, len_top]

@[simp] theorem idx_bot (L K : T.Lat) : (⊥ : T.Sub).idx L K = 0 := by
  simp [idx]

@[simp] theorem rank_top : (⊤ : T.Sub).rank = T.rank := by
  rw [rank_eq_idx _ 0, idx_top, Lat.idx_eq, Lat.len_down, mul_one, sub_sub_cancel]

@[simp] theorem rank_bot : (⊥ : T.Sub).rank = 0 := by rw [rank_eq_idx _ 0, idx_bot]


theorem inclWin_cut {V} (h : V ≤ U) (L K) :
    (U.inclWin L K).map ((U.subSub V h).cut (U.subLat L) (U.subLat K)) = V.cut L K := by
  ext z
  rw [Obj.Hom.mem_map, mem_cut]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
    rw [inclWin_cls]
    exact ⟨⟨U.incl x,x.property⟩,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_, ?_, U.inclWin_cls L K ⟨⟨x,h hx⟩,x.property⟩⟩
    exact mem_cut.mpr ⟨⟨⟨x,h hx⟩,x.property⟩,hx,rfl⟩

theorem len_cut_subSub {V} (h : V ≤ U) (L K) :
    len ((U.subSub V h).cut (U.subLat L) (U.subLat K)) = len (V.cut L K) := by
  rw [← U.inclWin_cut h, Obj.Hom.len_map_of_injective (U.inclWin_injective ..)]

theorem idx_subSub {V} (h : V ≤ U) (L K) :
    (U.subSub V h).idx (U.subLat L) (U.subLat K) = V.idx L K := by
  rw [idx, idx, len_cut_subSub, len_cut_subSub]

theorem rank_subSub {V} (h : V ≤ U) : (U.subSub V h).rank = V.rank := by
  rw [V.rank_eq_idx 0, rank_eq_idx _ (U.subLat 0), ← subLat_down, idx_subSub]

theorem sends_proj (L) : U.proj.Sends L (U.quotLat L) :=
  fun _ hx => U.mem_quotLat.mpr ⟨_,hx,rfl⟩

def projWin (L K) := U.proj.win (U.sends_proj L) (U.sends_proj K)


@[simp] theorem projWin_cls (L K) (x) :
    U.projWin L K (L.cls K x) =
      (U.quotLat L).cls (U.quotLat K) ⟨U.proj x, U.sends_proj L x.property⟩ :=
  U.proj.win_cls _ _ x

theorem projWin_surjective (L K) : Function.Surjective (U.projWin L K) := by
  intro z
  obtain ⟨⟨x,hx⟩,rfl⟩ := (U.quotLat L).cls_surj (U.quotLat K) z
  obtain ⟨y,hy,rfl⟩ := U.mem_quotLat.mp hx
  exact ⟨_,U.projWin_cls L K ⟨y,hy⟩⟩

theorem ker_projWin {L K} (h : K ≤ L) : (U.projWin L K).ker = U.cut L K := by
  ext z
  rw [Obj.Hom.mem_ker, mem_cut]
  constructor
  · obtain ⟨x,rfl⟩ := L.cls_surj K z
    rw [projWin_cls, Lat.cls_eq_zero]
    intro hx
    obtain ⟨y,hy,e⟩ := U.mem_quotLat.mp hx
    refine ⟨⟨x.val-y, L.sub_mem x.property (h hy)⟩, (U.qeq ..).mp e.symm, ?_⟩
    rw [Lat.cls_eq_cls]
    simpa using K.neg_mem hy
  · rintro ⟨x,hx,rfl⟩
    rw [projWin_cls, Lat.cls_eq_zero]
    change U.proj x ∈ _
    rw [(U.proj_eq_zero _).mpr hx]
    exact Lat.zero_mem _


theorem quotient_cut {V} (h : U ≤ V) (L K) :
    (U.quotSub V h).cut (U.quotLat L) (U.quotLat K) = (U.projWin L K).map (V.cut L K) := by
  ext z
  rw [Obj.Hom.mem_map, mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hV,rfl⟩
    obtain ⟨y,hy,rfl⟩ := U.mem_quotLat.mp hx
    refine ⟨_, ?_, U.projWin_cls L K ⟨y,hy⟩⟩
    exact mem_cut.mpr ⟨_,U.proj_mem_quotSub.mp hV,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
    rw [projWin_cls]
    exact ⟨_,U.proj_mem_quotSub.mpr hx,rfl⟩

theorem len_cut_quotSub {V} (h : U ≤ V) {L K} (hk : K ≤ L) :
    len ((U.quotSub V h).cut (U.quotLat L) (U.quotLat K)) =
      len (V.cut L K) - len (U.cut L K) := by
  rw [quotient_cut, Obj.Hom.len_map, U.ker_projWin hk, gap_of_ge (cut_mono h ..)]

theorem quotLat_mono : Monotone U.quotLat :=
  fun _ _ h => AddSubgroup.map_mono h

theorem quotLat_down (L : T.Lat) (s) : U.quotLat (L.down s) = (U.quotLat L).down s := by
  ext x
  rw [U.mem_quotLat, Lat.mem_down]
  simp only [Lat.mem_down, U.mem_quotLat]
  constructor

  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(U.proj.map_roll ..).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,U.proj.map_roll ..⟩

theorem idx_quotSub {V} (h : U ≤ V) (L K) :
    (U.quotSub V h).idx (U.quotLat L) (U.quotLat K) = V.idx L K - U.idx L K := by
  have step {L K} (hk : K ≤ L) :
      (U.quotSub V h).idx (U.quotLat L) (U.quotLat K) = V.idx L K - U.idx L K := by
    rw [idx_of_le _ (U.quotLat_mono hk), U.len_cut_quotSub h hk,
      V.idx_of_le hk, U.idx_of_le hk, sub_div]
  rw [← idx_add _ _ (U.quotLat (L ⊓ K)), step inf_le_left, idx_comm (U.quotSub ..),
    step inf_le_right, V.idx_comm K, U.idx_comm K,
    ← V.idx_add L (L ⊓ K) K, ← U.idx_add L (L ⊓ K) K]
  ring

theorem rank_quotSub {V} (h : U ≤ V) :
    (U.quotSub V h).rank = V.rank - U.rank := by
  rw [V.rank_eq_idx 0, U.rank_eq_idx 0, rank_eq_idx _ (U.quotLat 0),
    ← quotLat_down, idx_quotSub]


@[simp] theorem quotSub_top : U.quotSub ⊤ le_top = ⊤ := by
  ext x; obtain ⟨x,rfl⟩ := U.proj_surjective x; simp

theorem rank_quot : U.quot.rank = T.rank - U.rank := by
  simpa using U.rank_quotSub le_top

theorem idx_quotLat (L K) :
    (U.quotLat L).idx (U.quotLat K) = L.idx K - U.idx L K := by
  simpa using U.idx_quotSub le_top L K

end Sub
end OAI.NumberTheory.ShaFiniteness.Tower
