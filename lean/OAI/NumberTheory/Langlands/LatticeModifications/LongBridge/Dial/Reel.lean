module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Get

import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Shifting and lattice arithmetic. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

lemma seed_tau (ht : 0 ≤ t) (x : El X) :
    d.seed (d.τ t X x) = Tube.move (-t) (d.seed x) := by
  refine Tube.ext fun s => ?_
  have h : s + -t ≤ s := by simpa
  rw [Tube.eval_move, ← Tube.compat _ h, sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg,
    seed_eval, seed_eval, Pole.lower_incl, spot_tau]

lemma get_move (ht : 0 ≤ t) (L : BL (d.roll X)) :
    d.get (L.move t) = (d.τ t X).pull (d.get L) := by
  exact Sb.ext fun x => by rw [Mor.mem_pull, mem_get, mem_get, BL.mem_move, seed_tau _ ht]

variable {d} {L M : BL (d.roll X)}

lemma Flat.get_slab (hx : d.Flat X) (t : ℝ) :
    d.get ((BL.base (d.roll X)).move (-t)) = d.slab X t := by
  rw [← hx.ker_clip]
  refine Sb.ext fun x => ?_
  rw [mem_get, BL.mem_move_base, neg_neg, seed_eval, Mor.mem_ker]
  exact (map_eq_zero_iff _ (Pole.incl_injective ..))

lemma Flat.get_move_neg (hx : d.Flat X) (ht : 0 ≤ t) (l : L ≤ BL.base _) :
    d.get (L.move (-t)) = (d.τ t X).push (d.get L) := by
  have h : d.get (L.move (-t)) ≤ (d.τ t X).range := by
    rw [← slab, ← hx.get_slab]
    exact d.get_mono (BL.move_le_move.mpr l)
  calc
    _ = (d.τ t X).push ((d.τ t X).pull (d.get (L.move (-t)))) := by
      rw [Mor.push_pull, inf_eq_left.mpr h]
    _ = _ := by rw [← d.get_move ht, BL.move_move]; simp

variable {S T : Sb X}

lemma Flat.lat_eq (hx : d.Flat X) (l : L ≤ BL.base _) (e : d.get L = S) : d.lat S = L :=
  e ▸ hx.lat_get l

lemma Flat.lat_le_lat (hx : d.Flat X) (s : d.Thick S) (t : d.Thick T) :
    d.lat S ≤ d.lat T ↔ S ≤ T := by
  rw [hx.lat_le_iff s, hx.get_lat t]

lemma Flat.lat_mono (hx : d.Flat X) (s : d.Thick S) (h : S ≤ T) : d.lat S ≤ d.lat T :=
  (hx.lat_le_lat s (s.mono h)).mpr h

lemma Flat.lat_inf (hx : d.Flat X) (s : d.Thick S) (t : d.Thick T) :
    d.lat (S ⊓ T) = d.lat S ⊓ d.lat T :=
  hx.lat_eq (inf_le_left.trans (hx.lat_le s)) (by rw [d.get_inf, hx.get_lat s, hx.get_lat t])

lemma Flat.lat_sup (hx : d.Flat X) (s : d.Thick S) (t : d.Thick T) :
    d.lat (S ⊔ T) = d.lat S ⊔ d.lat T :=
  hx.lat_eq (sup_le (hx.lat_le s) (hx.lat_le t))
    (by rw [hx.get_sup (hx.lat_le s), hx.get_lat s, hx.get_lat t])

lemma Flat.lat_top (hx : d.Flat X) : d.lat (⊤ : Sb X) = BL.base _ :=
  hx.lat_eq le_rfl (d.get_base _)

lemma Flat.lat_push (hx : d.Flat X) (ht : 0 ≤ t) (h : d.Thick S) :
    d.lat ((d.τ t X).push S) = (d.lat S).move (-t) := by
  apply hx.lat_eq
  · simpa using BL.move_mono (hx.lat_le h) (neg_nonpos.mpr ht)
  · rw [hx.get_move_neg ht (hx.lat_le h), hx.get_lat h]

lemma Flat.lat_clip (hx : d.Flat X) (ht : 0 ≤ t) (h : d.Thick S) (k : d.Thick T) :
    d.lat (S ⊓ (d.τ t X).pull T) = d.lat S ⊓ (d.lat T).move t :=
  hx.lat_eq (inf_le_left.trans (hx.lat_le h)) (by
    rw [get_inf, d.get_move ht, hx.get_lat h, hx.get_lat k])

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
