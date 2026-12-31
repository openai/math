module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Seed

import OAI.NumberTheory.Langlands.AbelSbBasic

/-! The lattice correspondence below base. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

variable {L M : BL (d.roll X)}

lemma get_mono : Monotone (d.get (X := X)) :=
  fun _ _ h _ hx => h hx

lemma get_inf (L M : BL (d.roll X)) :
    d.get (L ⊓ M) = d.get L ⊓ d.get M := rfl

lemma seed_base (x : El X) : d.seed x ∈ BL.base _ := by
  rw [BL.mem_base, seed_eval]
  simpa only [Pole.lower_zero] using Pole.lower_same (d.spot 0 x)

lemma get_base (X) : d.get (BL.base (d.roll X)) = ⊤ :=
  top_unique (fun x _ => d.seed_base x)

variable {d}

lemma Flat.spot_surj (hx : d.Flat X) (t : ℝ) :
    Function.Surjective (d.spot (X := X) t) := hx.clip_epic t

lemma Flat.get_thick (hx : d.Flat X) (L : BL (d.roll X)) : d.Thick (d.get L) := by
  obtain ⟨t, S, rfl⟩ := L.exists_load
  use t
  rw [d.get_load, ← hx.ker_clip t]
  intro x hx
  rw [Mor.mem_ker] at hx
  rw [Mor.mem_pull, hx]
  exact Sb.zero_mem _

omit [Serre.Available.{0}] in
/-- A lattice cannot detect changing a sufficiently deep remainder. -/
lemma detects {C : Ac} [Abel C] [Tau C] {B : FB C} (L : BL B) :
    ∃ r, ∀ t ≥ r, ∀ u v : Tube B, Tube.eval t u = Tube.eval t v → (u ∈ L ↔ v ∈ L) := by
  obtain ⟨r,S,rfl⟩ := L.exists_load
  refine ⟨r, ?_⟩
  intro t ht u v e
  rw [BL.mem_load, BL.mem_load, ← Tube.compat u ht, ← Tube.compat v ht, e]

lemma Flat.dense (hx : d.Flat X) {u : Tube (d.roll X)} (h : u ∈ BL.base _) (t : ℝ) :
    ∃ x : El X, Tube.eval t (d.seed x) = Tube.eval t u := by
  have kap : Pole.lower t (Tube.eval t u) = 0 := by
    rcases le_total 0 t with ht|ht
    · simpa [BL.mem_base.mp h] using Tube.compat u ht
    rw [← Tube.compat u ht, BL.mem_base.mp h, map_zero, map_zero]
  obtain ⟨y,e⟩ := (Pole.lower_eq_zero ..).mp kap
  obtain ⟨x,rfl⟩ := hx.spot_surj t y
  exact ⟨x,e⟩

lemma Flat.le_iff (hx : d.Flat X) (l : L ≤ BL.base _) :
    L ≤ M ↔ d.get L ≤ d.get M := by
  refine ⟨fun h => d.get_mono h, ?_⟩
  intro h u hu
  obtain ⟨r,hr⟩ := detects L
  obtain ⟨s,hs⟩ := detects M
  obtain ⟨x,e⟩ := hx.dense (l hu) (max r s)
  have xl : x ∈ d.get L := (hr _ (le_max_left ..) _ _ e).mpr hu
  exact (hs _ (le_max_right ..) _ _ e).mp (h xl)

lemma Flat.eq_iff (hx : d.Flat X) (l : L ≤ BL.base _) (m : M ≤ BL.base _) :
    L = M ↔ d.get L = d.get M := by
  rw [le_antisymm_iff, hx.le_iff l, hx.le_iff m, ← le_antisymm_iff]

variable {S : Sb X}

/-- A visible window cut gives a lattice below base. -/
lemma load_ofSb_le_base (ht : 0 ≤ t) (S : Sb (win t (d.roll X))) :
    BL.load t (Piece.ofSb S) ≤ BL.base _ := by
  have : BL.load t (Piece.cap (d.roll X) t) = BL.base _ := by
    rw [BL.load_cap _ t ht, sub_self, BL.move_zero]
  rw [← this, BL.load_le_load]
  exact Piece.ofSb_le_cap _

lemma Flat.lat_spec (hx : d.Flat X) (h : d.Thick S) :
    d.lat S ≤ BL.base _ ∧ d.get (d.lat S) = S := by
  obtain ⟨t,ht,hts⟩ := h.ge 0
  let T : Sb (win t (d.roll X)) := d.box ((d.clip X t).push S)
  refine Classical.epsilon_spec (p := fun L => L ≤ BL.base _ ∧ d.get L = S) ?_
  refine ⟨_, load_ofSb_le_base ht T, ?_⟩
  rw [d.get_load, Piece.atWin_ofSb]
  change (d.clip X t).pull ((d.clip X t).push S) = S
  rw [Mor.pull_push, hx.ker_clip, sup_eq_left.mpr hts]

lemma Flat.lat_le (hx : d.Flat X) (h : d.Thick S) : d.lat S ≤ BL.base _ :=
  (hx.lat_spec h).1

lemma Flat.get_lat (hx : d.Flat X) (h : d.Thick S) : d.get (d.lat S) = S :=
  (hx.lat_spec h).2

lemma Flat.lat_get (hx : d.Flat X) (l : L ≤ BL.base _) : d.lat (d.get L) = L :=
  let h := hx.get_thick L
  (hx.eq_iff (hx.lat_le h) l).mpr (hx.get_lat h)

lemma Flat.lat_le_iff (hx : d.Flat X) (h : d.Thick S) :
    d.lat S ≤ L ↔ S ≤ d.get L := by
  rw [hx.le_iff (hx.lat_le h), hx.get_lat h]

lemma seed_sub (d : Dial g) (x y : El X) : d.seed (x-y) = d.seed x - d.seed y := by
  refine Tube.ext fun t => ?_
  have : d.spot t (x-y) = d.spot t x - d.spot t y :=
    (d.clip X t).map_sub _ _
  rw [map_sub, seed_eval, seed_eval, seed_eval, this, map_sub]

lemma Flat.get_sup (hx : d.Flat X) (l : L ≤ BL.base _) :
    d.get (L ⊔ M) = d.get L ⊔ d.get M := by
  apply le_antisymm _ (sup_le (d.get_mono le_sup_left) (d.get_mono le_sup_right))
  intro x hx'
  obtain ⟨r,hr⟩ := detects L
  obtain ⟨s,hs⟩ := detects M
  rw [mem_get, BL.mem_sup] at hx'
  obtain ⟨u,hu,v,hv,e⟩ := hx'
  obtain ⟨y,ey⟩ := hx.dense (l hu) (max r s)
  have yl : y ∈ d.get L := (hr _ (le_max_left ..) _ _ ey).mpr hu
  have vm : x-y ∈ d.get M := by
    rw [mem_get]
    refine (hs _ (le_max_right r s) _ _ ?_).mpr hv
    rw [seed_sub, map_sub, ey, ← e, map_add, add_sub_cancel_left]
  exact Sb.mem_sup.mpr ⟨y,yl,_,vm,add_sub_cancel ..⟩

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
