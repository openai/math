module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
public import OAI.Combinatorics.Langlands.GapConnection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Operations to transport aperture cuts

A gap adjunction for window cuts, such as image and inverse image
along any (opposite) arrow of windows, keeping track also of
evaluated gaps. On any cut on which no length is lost, this induces
an isomorphism up to the image cut (`Fast`).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open Combinatorics.Langlands

open ArithmeticIntersections OrderDual
open scoped Ac

variable {R : Arith} {X Y : R.C} [Arith.IsTorsion X] [Arith.IsTorsion Y]
variable {v : R.Place}

theorem rk_ap (x : Sb X) : rk (toDual x) = rk (⊤ : Sb X) - rk x := by
  rw [rk_toDual, Ranked.dualOffset_eq, Arith.rk_sb_bot, zero_add]

theorem rk_ap_bot : rk (⊥ : (Sb X)ᵒᵈ) = 0 := (rk_ap ⊤).trans (sub_self _)

structure Ferry (l : (Sb X)ᵒᵈ → (Sb Y)ᵒᵈ) (u : (Sb Y)ᵒᵈ → (Sb X)ᵒᵈ) : Prop where
  gc : GapConnection l u
  loc {v : R.Place} [v.Resident X] [v.Resident Y] (e : v.Eval)
    (x : (Sb X)ᵒᵈ) (y : (Sb Y)ᵒᵈ) :
    e.gap y.ofDual (l x).ofDual = e.gap (u y).ofDual x.ofDual

namespace Ferry

lemma via (f : Mor Y X) :
    Ferry (fun x => toDual (f.pull x.ofDual)) (fun y => toDual (f.push y.ofDual)) where
  gc x y :=
    (gap_toDual _ y.ofDual).trans <|
      (Arith.torsion_gap_gc f _ _).symm.trans (gap_toDual x.ofDual _).symm
  loc e _ _ :=
    (e.gap_gc Arith.Place.Resident.local_obj Arith.Place.Resident.local_obj f _ _).symm

variable {l : (Sb X)ᵒᵈ → (Sb Y)ᵒᵈ} {u : (Sb Y)ᵒᵈ → (Sb X)ᵒᵈ}

structure Fast (l : (Sb X)ᵒᵈ → (Sb Y)ᵒᵈ) (u : (Sb Y)ᵒᵈ → (Sb X)ᵒᵈ)
    (a : (Sb X)ᵒᵈ) : Prop extends Ferry l u where
  rank : rk (l a) = rk a

section
variable (f : Ferry l u)
include f

theorem mono : Monotone l := f.gc.galois.monotone_l
theorem bot : l ⊥ = ⊥ := f.gc.galois.l_bot
theorem sup (x z) : l (x ⊔ z) = l x ⊔ l z := f.gc.galois.l_sup
theorem onto {x y} (h : y ≤ l x) : l (x ⊓ u y) = y := by
  rw [f.gc.l_inf_u, inf_eq_right.mpr h]

theorem rk_eq (x) : rk (l x) = rk x - rk (x ⊓ u ⊥) := by
  have h := f.gc x ⊥
  rwa [gap, inf_bot_eq, rk_ap_bot, sub_zero] at h

theorem rk_le (x) : rk (l x) ≤ rk x := by
  rw [f.rk_eq]
  exact sub_le_self _ (rk_ap_bot.symm.trans_le (rk_mono bot_le))

theorem fast {x} (h : rk x ≤ rk (l x)) : Fast l u x :=
  ⟨f, le_antisymm (f.rk_le x) h⟩

theorem fast_of_bot {x} (h : x ⊓ u ⊥ = ⊥) : Fast l u x :=
  ⟨f, by rw [f.rk_eq, h, rk_ap_bot, sub_zero]⟩

variable [v.Resident X] [v.Resident Y] {e : v.Eval}

theorem ele_iff {x y} : e.ele (l x) y ↔ e.ele x (u y) := by
  rw [e.ele_iff, e.ele_iff, f.loc]

theorem ele {x z} (h : e.ele x z) : e.ele (l x) (l z) :=
  f.ele_iff.mpr (h.trans (e.ele_of_le (f.gc.galois.le_u_l z)))

theorem eeq {x z} (h : e.eeq x z) : e.eeq (l x) (l z) := ⟨f.ele h.1, f.ele h.2⟩

theorem elength_eq (e : v.Eval) (x) :
    e.elength (l x) = e.elength x - e.elength (x ⊓ u ⊥) :=
  (e.elength_eq_gap _).trans <| (f.loc e x ⊥).trans (e.elength_sub ..).symm

end

namespace Fast
variable {a x z : (Sb X)ᵒᵈ} (f : Fast l u a)
include f

theorem ker : a ⊓ u ⊥ = ⊥ := by
  have k := f.rk_eq a
  rw [f.rank] at k
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_ap_bot]
  linarith only [k]

theorem smaller (hx : x ≤ a) : Fast l u x :=
  f.fast_of_bot (bot_unique ((inf_le_inf_right _ hx).trans_eq f.ker))

theorem rank_eq (hx : x ≤ a) : rk (l x) = rk x := (f.smaller hx).rank

theorem back (hx : x ≤ a) : a ⊓ u (l x) = x := by
  rw [f.gc.u_l, sup_comm, ← inf_sup_assoc_of_le _ hx, f.ker, bot_sup_eq]

theorem le_iff (hx : x ≤ a) (hz : z ≤ a) :
    l x ≤ l z ↔ x ≤ z :=
  ⟨fun h => (le_inf hx ((f.gc.galois _ _).mp h)).trans_eq (f.back hz),
    fun h => f.mono h⟩

theorem inj (hx : x ≤ a) (hz : z ≤ a) (h : l x = l z) : x = z := by
  rw [← f.back hx, h, f.back hz]

theorem inf (hx : x ≤ a) (hz : z ≤ a) :
    l (x ⊓ z) = l x ⊓ l z := by
  rw [← f.gc.l_inf_u]
  congr 1
  exact (show x ⊓ z = x ⊓ (a ⊓ u (l z)) by rw [f.back hz]).trans (by
    rw [← inf_assoc, inf_eq_left.mpr hx])

variable [v.Resident X] [v.Resident Y] (e : v.Eval)

theorem elength : e.elength (l a) = e.elength a := by
  rw [f.elength_eq, f.ker, e.elength_bot, sub_zero]

theorem ele_l (hx : x ≤ a) (hz : z ≤ a) : e.ele (l x) (l z) ↔ e.ele x z := by
  rw [Arith.Place.Eval.ele, ← f.inf hx hz, (f.smaller hx).elength,
    (f.smaller (inf_le_left.trans hx)).elength]
  rfl

theorem eeq_l (hx : x ≤ a) (hz : z ≤ a) : e.eeq (l x) (l z) ↔ e.eeq x z :=
  and_congr (f.ele_l e hx hz) (f.ele_l e hz hx)

end Fast

theorem via_epic {f : Mor Y X} (hf : f.Epic) (a) :
    Fast (fun x => toDual (f.pull x.ofDual)) (fun y => toDual (f.push y.ofDual)) a := by
  refine (via f).fast_of_bot ?_
  rw [ofDual_bot, Mor.push_top, hf.range, toDual_top, inf_bot_eq]

end Ferry
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
