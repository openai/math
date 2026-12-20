module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Iso
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.More

/-!
# Isomorphisms, lattices and subobjects
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Tower

open Stage Obj Filter OAI.NumberTheory.HeckeWeil.AR

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

namespace Hom

theorem sends_tail (f : T ⟶ₜ S) (L : T.Lat) : ∃ b, f.Sends L (S.tail b) := by
  obtain ⟨a,ha⟩ := L.upper
  obtain ⟨b,hb⟩ := (f.safe a).exists
  obtain ⟨_,_,h⟩ := (hb b).exists
  exact ⟨b, fun x hx => (h ⟨x,ha hx⟩).choose⟩

theorem sends_of_tail (f : T ⟶ₜ S) (K : S.Lat) : ∃ a, f.Sends (T.tail a) K := by
  obtain ⟨b,hb⟩ := f.sends_tail (T.tail 0)
  obtain ⟨c,hc⟩ := K.lower
  have h := hb.down (c-b)
  rw [Lat.tail_down, Lat.tail_down, add_sub_cancel] at h
  exact ⟨_, fun _ hx => hc (h hx)⟩

end Hom

namespace Iso

variable (e : T ≅ₜ S)

theorem bijective : Function.Bijective e := e.toEquiv.bijective

@[simp] theorem hom_apply (x) : e.hom x = e x := rfl
@[simp] theorem inv_apply (x) : e.inv x = e.symm x := rfl
@[simp] theorem refl_apply (x : T) : refl T x = x := rfl
@[simp] theorem trans_apply (f : S ≅ₜ R) (x) : e.trans f x = f (e x) := rfl
@[simp] theorem symm_symm : e.symm.symm = e := rfl


@[simp] theorem map_roll (s x) : e (T.roll s x) = S.roll s (e x) := e.hom.map_roll s x

theorem adm {P} (h : T.Adm P) : S.Adm (fun x => P (e.symm x)) := by
  intro a b
  obtain ⟨c,hc⟩ := e.inv.sends_tail (S.tail a)
  refine (h.project ((Reads.see a b).pre e.hom.safe) c).congr ?_
  intro y
  constructor
  · rintro ⟨x,hx,h',rfl⟩
    refine ⟨_,?_,rfl⟩
    change P (e.symm (e x))
    rwa [symm_apply_apply]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨e.symm x, hc x.property⟩,hx,?_⟩
    change ∃ h, S.see a b ⟨e (e.symm x),h⟩ = _
    rw [apply_symm_apply]
    exact ⟨x.property,rfl⟩

def lat (L : T.Lat) : S.Lat where
  sg := L.sg.comap e.inv.toAdd
  adm := e.adm L.adm
  lower := e.inv.sends_of_tail L
  upper := by
    obtain ⟨b,hb⟩ := e.hom.sends_tail L
    refine ⟨b, fun y hy => ?_⟩
    rw [← e.apply_symm_apply y]
    exact hb hy
  rolls := by
    intro s hs y hy
    change e.symm (S.roll s y) ∈ L
    rw [map_roll]
    exact L.rolls hs hy


def sub (U : T.Sub) : S.Sub where
  sg := U.sg.comap e.inv.toAdd
  adm := e.adm U.adm
  closed := by
    intro x hx
    apply U.closed (e.symm x)
    intro a
    obtain ⟨b,hb⟩ := e.inv.sends_of_tail (T.tail a)
    obtain ⟨y,hy,hxy⟩ := hx b
    exact ⟨e.symm y,hy,by rw [← map_sub]; exact hb hxy⟩
  rolls := by
    intro s y hy
    change e.symm (S.roll s y) ∈ U
    rw [map_roll]
    exact U.rolls s hy

theorem mem_lat (L x) : x ∈ e.lat L ↔ e.symm x ∈ L := Iff.rfl

@[simp] theorem apply_mem_lat (L x) : e x ∈ e.lat L ↔ x ∈ L := by simp [mem_lat]

@[simp] theorem lat_refl (L : T.Lat) : (refl T).lat L = L := by ext; rfl

theorem lat_trans (f : S ≅ₜ R) (L) : (e.trans f).lat L = f.lat (e.lat L) := by ext; rfl

@[simp] theorem lat_symm_lat (L) : e.symm.lat (e.lat L) = L := by ext; simp [mem_lat]

@[simp] theorem lat_lat_symm (L) : e.lat (e.symm.lat L) = L := e.symm.lat_symm_lat _

theorem lat_mono : Monotone e.lat := fun _ _ h _ hx => h hx


theorem mem_sub (L x) : x ∈ e.sub L ↔ e.symm x ∈ L := Iff.rfl

@[simp] theorem apply_mem_sub (L x) : e x ∈ e.sub L ↔ x ∈ L := by simp [mem_sub]

@[simp] theorem sub_refl (L : T.Sub) : (refl T).sub L = L := by ext; rfl

theorem sub_trans (f : S ≅ₜ R) (L) : (e.trans f).sub L = f.sub (e.sub L) := by ext; rfl

@[simp] theorem sub_symm_sub (L) : e.symm.sub (e.sub L) = L := by ext; simp [mem_sub]

@[simp] theorem sub_sub_symm (L) : e.sub (e.symm.sub L) = L := e.symm.sub_symm_sub _

theorem sub_mono : Monotone e.sub := fun _ _ h _ hx => h hx


theorem lat_le {L K} : e.lat L ≤ K ↔ e.hom.Sends L K := by
  constructor
  · exact fun h _ hx => h ((e.apply_mem_lat ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    rw [apply_mem_lat]
    exact fun hx => h hx

theorem sub_le {U V} : e.sub U ≤ V ↔ e.hom.Carries U V := by
  constructor
  · exact fun h _ hx => h ((e.apply_mem_sub ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    rw [apply_mem_sub]
    exact fun hx => h hx

theorem lat_down (L : T.Lat) (s) : e.lat (L.down s) = (e.lat L).down s := by
  ext x
  obtain ⟨x,rfl⟩ := (S.roll s).surjective x
  simp [mem_lat]

theorem sends (L) : e.hom.Sends L (e.lat L) := e.lat_le.mp le_rfl
theorem carries (U) : e.hom.Carries U (e.sub U) := e.sub_le.mp le_rfl

theorem sub_eq {U V} (h : e.hom.Carries U V) (k : e.inv.Carries V U) : e.sub U = V :=
  le_antisymm (e.sub_le.mpr h) k

theorem lat_eq {L K} (h : e.hom.Sends L K) (k : e.inv.Sends K L) : e.lat L = K :=
  le_antisymm (e.lat_le.mpr h) k


theorem cut_sub (U L K) :
    (e.sub U).cut (e.lat L) (e.lat K) =
      (e.hom.win (e.sends L) (e.sends K)).map (U.cut L K) := by
  ext z
  rw [Obj.Hom.mem_map, Sub.mem_cut]
  constructor
  · rintro ⟨⟨y,hy⟩,hyU,rfl⟩
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    refine ⟨L.cls K ⟨x,(e.apply_mem_lat ..).mp hy⟩,
      Sub.mem_cut.mpr ⟨_,(e.apply_mem_sub U x).mp hyU,rfl⟩,?_⟩
    rw [Tower.Hom.win_cls]; rfl
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz
    rw [Tower.Hom.win_cls]
    exact ⟨_,(e.apply_mem_sub U x).mpr hx,rfl⟩

theorem win_injective (L K) :
    Function.Injective (e.hom.win (e.sends L) (e.sends K)) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  simp

theorem len_cut_sub (U L K) :
    len ((e.sub U).cut (e.lat L) (e.lat K)) = len (U.cut L K) := by
  rw [cut_sub, Obj.Hom.len_map_of_injective (e.win_injective L K)]

theorem idx_sub (U L K) : (e.sub U).idx (e.lat L) (e.lat K) = U.idx L K := by
  rw [Sub.idx, Sub.idx, len_cut_sub, len_cut_sub]


theorem rank_sub (U) : (e.sub U).rank = U.rank := by
  rw [U.rank_eq_idx 0, Sub.rank_eq_idx _ (e.lat 0), ← e.lat_down, idx_sub]

@[simp] theorem sub_top : e.sub ⊤ = ⊤ := by ext; rfl

theorem idx_lat (L K) : (e.lat L).idx (e.lat K) = L.idx K := by
  simpa using e.idx_sub ⊤ L K

include e in
theorem rank_eq : T.rank = S.rank := by
  simpa using (e.rank_sub ⊤).symm

end Iso
end OAI.NumberTheory.ShaFiniteness.Tower
