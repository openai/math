module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx

/-!
# Lattice modifications along a subobject

`U.part L K` keeps `K` and adds in the part of `L` lying over the full
subobject `U`. The index gained for `K ≤ L` is the subobject
index there (and similarly upon restricting to any larger subobject).

`U.move d L` keeps the part over `U`, pushing the rest down by depth
`d`. Includes the loss estimate on any other subobject and (exactly)
on the whole.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Tower
open Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {H : Stage} {M : H.Motion} {T : Tower M}
namespace Sub

theorem adm_part (U : T.Sub) (L K : T.Lat) :
    T.Adm (· ∈ L.sg ⊓ U.sg ⊔ K.sg) := by
  have h : T.Adm (· ∈ L.sg ⊓ U.sg) := by
    rw [inf_comm]
    exact U.adm.inter L.adm L.lower.choose_spec
  obtain ⟨a,ha⟩ := (L.prod K).upper
  refine ((h.prod K.adm).image a (fun _ hp => ha ⟨hp.1.1,hp.2⟩)
    (T.fst T + T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_,hp,e⟩ => ⟨_,hp.1,_,hp.2,e⟩,
    fun ⟨y,h,_,k,e⟩ => ⟨(y,_),⟨h,k⟩,e⟩⟩

def part (U : T.Sub) (L K : T.Lat) : T.Lat where
  sg := L.sg ⊓ U.sg ⊔ K.sg
  adm := U.adm_part L K
  rolls := by
    intro s h x k
    obtain ⟨_,hy,_,hz,rfl⟩ := AddSubgroup.mem_sup.mp k
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨L.rolls h hy.1, U.rolls s hy.2⟩, _, K.rolls h hz, rfl⟩
  lower := let ⟨a,h⟩ := K.lower; ⟨a,h.trans le_sup_right⟩
  upper := let ⟨a,h,k⟩ := (L.upper_ev.and K.upper_ev).exists
           ⟨a,sup_le (le_trans inf_le_left h) k⟩

variable {U V W : T.Sub} {L K : T.Lat}

@[simp] theorem sg_part (U : T.Sub) (L K) :
    (U.part L K).sg = L.sg ⊓ U.sg ⊔ K.sg := rfl

theorem mem_part {x : T} :
    x ∈ U.part L K ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ K, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_part_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ U.part L K :=
  mem_part.mpr ⟨_, ⟨hl, hu⟩, _, K.zero_mem, add_zero _⟩

theorem le_part (U : T.Sub) (L K) : K ≤ U.part L K :=
  Lat.sg_le_sg.mp le_sup_right

theorem part_le (U : T.Sub) (h : K ≤ L) : U.part L K ≤ L :=
  Lat.sg_le_sg.mp (sup_le inf_le_left h)

theorem part_mono {L' K' : T.Lat} (h : U ≤ V) (hl : L ≤ L') (hk : K ≤ K') :
    U.part L K ≤ V.part L' K' :=
  Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf hl h) hk)

theorem part_down (U : T.Sub) (L K : T.Lat) (s : ℝ) :
    U.part (L.down s) (K.down s) = (U.part L K).down s := by
  ext x
  obtain ⟨x,rfl⟩ := (T.roll s).surjective x
  rw [Lat.roll_mem_down, mem_part, mem_part, (T.roll s).surjective.exists]
  simp_rw [(T.roll s).surjective.exists (p := fun z => z ∈ K.down s ∧ _)]
  simp [← map_add]

theorem subLat_part (hu : W ≤ U) (h : K ≤ L) :
    W.subLat (U.part L K) = W.subLat L :=
  le_antisymm (W.subLat_mono (U.part_le h))
    (fun x hl => mem_part_of_mem hl (hu x.property))

theorem idx_part_zero (hu : W ≤ U) (h : K ≤ L) : W.idx L (U.part L K) = 0 := by
  rw [← idx_subLat, subLat_part hu h, Lat.idx_self]

theorem cut_part_top (hu : U ≤ V) (L K) : V.cut (U.part L K) K = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨x,hx⟩,rfl⟩ := (U.part L K).cls_surj K x
  obtain ⟨y,⟨hl,hy⟩,z,hz,rfl⟩ := mem_part.mp hx
  refine mem_cut.mpr ⟨⟨y,mem_part_of_mem hl hy⟩, hu hy, ?_⟩
  rw [eq_comm, Lat.cls_eq_cls]
  simpa

theorem idx_part_gain (hu : U ≤ V) (h : K ≤ L) :
    V.idx (U.part L K) K = U.idx L K := by
  rw [← U.idx_add L (U.part L K), idx_part_zero le_rfl h, zero_add,
    idx_of_le _ (le_part ..), idx_of_le _ (le_part ..), cut_part_top hu, cut_part_top le_rfl]

theorem idx_part (hu : U ≤ V) (h : K ≤ L) :
    V.idx L (U.part L K) = V.idx L K - U.idx L K := by
  rw [← idx_part_gain hu h, eq_sub_iff_add_eq, idx_add]

theorem idx_part_le (hu : W ≤ U) (hv : W ≤ V) (h : K ≤ L) :
    V.idx L (U.part L K) ≤ V.idx L K - W.idx L K := by
  rw [← idx_part hv h]
  exact V.idx_anti_right _ (part_mono hu le_rfl le_rfl)

def move (U : T.Sub) (d : ℝ) (L : T.Lat) : T.Lat := U.part L (L.down d)

variable {d : ℝ}

theorem mem_move {x : T} :
    x ∈ U.move d L ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ L.down d, y + z = x :=
  mem_part

theorem mem_move_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ U.move d L :=
  mem_part_of_mem hl hu

theorem down_le_move (U : T.Sub) (d) (L : T.Lat) : L.down d ≤ U.move d L :=
  le_part ..

theorem move_le (U : T.Sub) (hd : 0 ≤ d) (L) : U.move d L ≤ L :=
  part_le _ (L.down_le hd)

theorem move_mono (hu : U ≤ V) (d) (hl : L ≤ K) : U.move d L ≤ V.move d K :=
  part_mono hu hl (Lat.down_mono d hl)

theorem move_down (U : T.Sub) (d) (L : T.Lat) (s) :
    U.move d (L.down s) = (U.move d L).down s := by
  rw [move, move, ← part_down, Lat.down_down, Lat.down_down, add_comm]

theorem idx_move (hu : U ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (U.move d L) = (V.rank - U.rank) * d := by
  rw [move, idx_part hu (L.down_le hd), idx_down, idx_down, sub_mul]

theorem idx_move_le (hu : W ≤ U) (hv : W ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (U.move d L) ≤ (V.rank - W.rank) * d := by
  rw [← idx_move hv hd L]
  exact V.idx_anti_right _ (move_mono hu _ le_rfl)

end Sub

namespace Hom

variable {S : Tower M} {f : T ⟶ₜ S} {U : T.Sub} {V : S.Sub}
  {L K : T.Lat} {L' K' : S.Lat}

theorem Carries.part (h : f.Carries U V) (hl : f.Sends L L') (hk : f.Sends K K') :
    f.Sends (U.part L K) (V.part L' K') := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Sub.mem_part.mp hx
  exact Sub.mem_part.mpr ⟨_, ⟨hl hy.1, h hy.2⟩, _, hk hz, (map_add f ..).symm⟩

theorem Carries.move (h : f.Carries U V) (d) (hl : f.Sends L L') :
    f.Sends (U.move d L) (V.move d L') :=
  h.part hl (hl.down d)

end Hom

end OAI.NumberTheory.ShaFiniteness.Tower
