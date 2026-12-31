module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show

/-!
# Band headroom and radial interpolation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Real FieldSetup

/-- Retreat ratio for extrapolation. -/
def nearTip (m : Micro) := 1 - m.lg⁻¹

lemma nearTip_mem (m : Micro) : nearTip m ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ m.lg_gt),sub_lt_self _ (inv_pos.mpr m.lg_pos)⟩

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

namespace Show

variable (A : Show q s t m u) (i : S.clock.Osc)

def room := A.z i + 3 * (u * A.g) / 4

lemma room_pos : 0 < A.room i :=
  add_pos_of_nonneg_of_pos (A.hz i).1 (by have := A.gap_pos; positivity)

lemma room_le : A.room i ≤ u * (A.B + A.g) := by
  unfold room
  linarith [(A.hz i).2,A.gap_pos]

lemma le_nearTip_room {d} (hd : d ∈ A.rows) :
    d i ≤ nearTip m * A.room i := by
  have hh : m.lg⁻¹ * A.room i ≤ u * A.g / 4 := by
    growth [A.hm,A.hg,A.hb,A.hu,A.room_pos i,A.room_le i]
  rw [nearTip,sub_mul,one_mul]
  unfold room at *
  linarith [row_le hd i]

lemma room_cap (j) {w} (h : w ≤ spread A.B A.g A.width) :
    (A.band i j w).hi * A.room i ≤ (A.band i j w).cap := by
  have room := A.room_le i
  have u' := A.hu
  have g := A.hg.pos
  have B := A.hb.pos
  have r : w * A.room i ≤ u * A.g / 16 := by
    calc
      _ ≤ (A.g / (16 * (A.B + A.g))) * (u * (A.B + A.g)) :=
        mul_le_mul (h.trans (min_le_right ..)) room (A.room_pos i).le (by positivity)
      _ = _ := by field_simp
  rw [cap,request_hi,request_depth,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ request_lo_pos.le
  rw [add_mul,one_mul]
  unfold Show.room at r ⊢
  linarith [A.gap_pos]

lemma fits (j) {w} (h : w ∈ Set.Ioc 0 (spread A.B A.g A.width)) {a b}
    (ha : a ∈ Set.Icc 0 (A.room i)) (hb : b ∈ Set.Icc 0 (A.room i)) :
    (A.band i j w).Fits ⟨(A.band i j w).cap,a,b⟩ := by
  have hi := (A.op i j h.1).hi_pos.le
  have r := A.room_cap i j h.2
  exact ⟨ha.1,hb.1,(mul_le_mul_of_nonneg_left ha.2 hi).trans r,
    (mul_le_mul_of_nonneg_left hb.2 hi).trans r,le_rfl⟩

end Show
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
