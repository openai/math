module

public import OAI.NumberTheory.ShaFiniteness.Tape.Profile

/-!
# Overlap of blocks, and digit exhaustion

* `overlap` exact overlap formula for two radix blocks.
* `overlap_sections` overlap of two blocks of sections is again one block of sections.
* `len_digit_sec`, `Opt.digit_sec` digit lengths when `q` is absent from constraints.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {S : Square D} (t : Tape S)
variable (q : Nat.Primes) {d v w : ℝ}

section Overlap
variable [t.Digits]

theorem digit_pow_ker (hd : 0 ≤ d) (h : v + d ≤ w) :
    (S.send (D.pow q d) v w).range ≤ (t.digit q d w).ker := by
  rw [t.digit_ker q hd,
    ← S.send_comp_one (D.good_pow q hd) (D.wc_pow q hd (show w-d+d ≤ w by linarith))
      (show v ≤ w-d by linarith)]
  rw [← Hom.map_top, Hom.comp_map]
  exact Hom.map_le_range ..

theorem ker_digit (hd : 0 ≤ d) (h : v + d = w) :
    (t.digit q d w).ker = (S.send (D.pow q d) v w).range := by
  rw [t.digit_ker q hd,show w-d = v by linarith]

variable {s x y z : ℝ}
include t

/-- Overlap of blocks. -/
theorem overlap (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z)
    (U : (S.V x).obj.Cut) (V : (S.V y).obj.Cut) :
    (S.send 1 x z).map U ⊓ (S.send (D.pow q d) y z).map V =
      (S.send (D.pow q d) s z).map
        ((S.send (D.pow q d) s x).comap U ⊓ (S.send 1 s y).comap V) := by
  have hx : x ≤ z := by linarith
  have e := S.one_comp_send (D.good_pow q hd) hx (D.wc_pow _ hd hs.le)
  have h : (S.send 1 x z).map U ⊓ (S.send (D.pow q d) y z).map V ≤
      (S.send (D.pow q d) s z).range := by
    have hh : (S.send 1 x z).comap (t.digit q d z).ker = (S.send (D.pow q d) s x).range := by
      rw [← t.ker_digit q hd hs,← t.digit_prefix q d hx]
      rfl
    refine (inf_le_inf (Hom.map_le_range ..)
      ((Hom.map_le_range ..).trans (t.digit_pow_ker q hd hz))).trans ?_
    rw [← Hom.map_comap, hh,← Hom.map_top,← Hom.comp_map,e,Hom.map_top]
  conv_lhs =>
    rw [← inf_eq_right.mpr h,← Hom.map_comap,Hom.comap_inf]
    arg 2
    congr
    · rw [← e,Hom.comp_comap,Hom.comap_map_of_injective (S.send_one_inj hx)]
    · rw [← S.send_comp_one (D.good_pow q hd) (D.wc_pow _ hd hz) hy,Hom.comp_comap,
        Hom.comap_map_of_injective (S.send_pow_inj q hd hz)]

theorem overlap_sections {T} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    (S.send 1 x z).map (T x) ⊓ (S.send (D.pow q d) y z).map (T y) =
      (S.send (D.pow q d) s z).map (T s) := by
  rw [t.overlap q hd hs hy hz, hp hy, inf_eq_right.mpr]
  exact (Hom.gc ..).mp (h.pow q hd hs.le)

theorem len_overlap_sections {T} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    len ((S.send 1 x z).map (T x) ⊓ (S.send (D.pow q d) y z).map (T y)) =
      len (T s) := by
  rw [t.overlap_sections q h hp hd hs hy hz,
    Hom.len_map_of_injective (S.send_pow_inj q hd (by linarith))]

end Overlap

variable [t.Valid] {X : t.Cut}

theorem digit_sat_le_read (d w) (h : t.Small X) :
    (t.digit q d w).map (t.sat X w) ≤ t.read q d X := by
  rw [t.read_sat q d h]
  exact le_iSup (f := fun w => (t.digit q d w).map (t.sat X w)) w

variable {q} {B : t.Hist}

theorem ker_digit_sec (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d = w) (X) :
    t.sec B X w ⊓ (t.digit q d w).ker = (S.send (D.pow q d) v w).map (t.sec B X v) := by
  rw [t.ker_digit q hd hw, inf_comm, ← Hom.map_comap, t.comap_sec_block hq hd hw.le]

theorem len_digit_sec (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d = w) (X) :
    len ((t.digit q d w).map (t.sec B X w)) = len (t.sec B X w) - len (t.sec B X v) := by
  rw [Hom.len_map,gap_eq,t.ker_digit_sec hq hd hw,
    Hom.len_map_of_injective (S.send_pow_inj q hd hw.le)]

theorem ker_digit_sol (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d = w) :
    t.sol B w ⊓ (t.digit q d w).ker = (S.send (D.pow q d) v w).map (t.sol B v) := by
  simpa using t.ker_digit_sec hq hd hw ⊤

theorem len_digit_sol (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d = w) :
    len ((t.digit q d w).map (t.sol B w)) = len (t.sol B w) - len (t.sol B v) := by
  simpa using t.len_digit_sec hq hd hw ⊤

variable {t}

/-- Digit saturation for an optimizer. -/
theorem Opt.digit_sec {s} (h : t.Opt B s X) (hq : B.At (fun v => v.1 ≠ q))
    (hd : 0 ≤ d) (hw : s + d ≤ w) :
    (t.digit q d w).map (t.sec B X w) = t.read q d X := by
  refine eq_of_len_eq (((t.digit q d w).map_mono (t.sec_le_sat ..)).trans
    (t.digit_sat_le_read q d w h.small)) ?_
  rw [t.len_digit_sec hq hd (sub_add_cancel w d),h.len_sec (by linarith),h.len_sec (by linarith),
    t.len_read q hd h.small.adm]
  ring

end OAI.NumberTheory.ShaFiniteness.Tape
