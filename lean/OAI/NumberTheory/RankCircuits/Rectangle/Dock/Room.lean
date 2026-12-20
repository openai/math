/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Fog

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

namespace Chip
variable {A} (c : A.Chip)

def Lit (s : Stamp) := c.i ∈ A.g.active s.toBand

/-- Shift if relevant (clamped). -/
def index (s : Stamp) : Shift A.J :=
  ⟨min (A.g.lap s.toBand c.i) A.J,min_le_right ..⟩

open Classical in
def room (s : Stamp) : Cabin c.P := ⟨c.index s, if c.Lit s then s.m n else 0⟩

def freq (s) := rho p (c.room s).j * c.cell.b

lemma freq_pos (s) : 0 < c.freq s := mul_pos (rho_pos ..) c.cell.pos'

lemma slim (p) (s : Stamp) : Slim p s.toBand := slim_two p s.b_le

variable {c} {s t : Stamp}

lemma fog_lit : A.Fog s.a s.b c ↔ c.Lit s := fog_band s.toBand

lemma room_on (h : c.Lit s) : (c.room s).m = s.m n := ite_eq_left h

lemma room_off (h : ¬ c.Lit s) : (c.room s).m = 0 := ite_eq_right h

lemma slot_lap (h : c.Lit s) (l : s.b ≤ b) :
    ((c.room s).j : ℤ) = A.g.lap s.toBand c.i :=
  min_eq_left ((Mesh.lap_at h).bound (l.trans A.window))

lemma at_slot (h : c.Lit s) (l : s.b ≤ b) : A.g.At s.toBand c.i (c.room s).j := by
  rw [slot_lap h l]; exact Mesh.lap_at h


lemma freq_lit (h : c.Lit s) (l : s.b ≤ b) : s.a < c.freq s ∧ c.freq s < s.b :=
  ⟨(at_slot h l).left.trans (mul_lt_mul_of_pos_left c.cell.lt (rho_pos ..)),(at_slot h l).right⟩

lemma room_bound (c : A.Chip) (s) : (c.room s).m ≤ s.m n := by
  by_cases h : c.Lit s
  · exact (room_on h).le
  · rw [room_off h]; exact Nat.zero_le _

lemma lap_of_sub (l : t ≤ s) (h : c.Lit t) :
    A.g.lap s.toBand c.i = A.g.lap t.toBand c.i :=
  ((Mesh.lap_at h).mono l.1).lap (slim ..)

lemma room_part (c : A.Chip) (l : t ≤ s) : (c.room t).Part (c.room s) := by
  by_cases h : c.Lit t
  · right
    constructor
    · apply Subtype.ext; simp [room,index,lap_of_sub l h]
    · rw [room_on h, room_on (A.g.active_mono l.1 h)]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left l.2 (by positivity))
  · exact Or.inl (room_off h)

lemma fog_of_sub (l : t ≤ s) (h : c.Lit t) (x) :
    A.Fog s.a x c ↔ A.Fog t.a x c := by
  rw [fog_prefix (slim ..) (A.g.active_mono l.1 h),fog_prefix (slim ..) h,lap_of_sub l h]

end Chip

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

namespace Cell
variable {z}

@[internal] def Lit (c : z.Cell p) (s : Slot) := ★(c.Lit s)

@[internal] def pitch (c : z.Cell p) (s : Slot) := ★(c.freq s)

@[internal] def panes (c : z.Cell p) (s : Slot) := ★((c.room s).m)

@[trop_trigger pitch] lemma pitch_pos (c : z.Cell p) (s) : 0 < c.pitch s := by
  standardize; exact c.freq_pos s

variable {c : z.Cell p} {s t : Slot}

lemma Lit.panes (h : c.Lit s) : c.panes s = s.m z.n := by
  standardize with h; exact Atlas.Chip.room_on h

lemma panes_off (h : ¬ c.Lit s) : c.panes s = 0 := by
  standardize with h; exact Atlas.Chip.room_off h

lemma Lit.pitch (h : c.Lit s) (hs : z.Live s) :
    s.a < c.pitch s ∧ c.pitch s < s.b := by
  have l : s.b ≤ z.bar := by trop
  standardize with h l; exact Atlas.Chip.freq_lit h l

lemma fog_lit : c ∈ z.fog s.a s.b ↔ c.Lit s := by
  standardize; exact Atlas.Chip.fog_lit

lemma Lit.fog (h : c.Lit t) (l : t ≤ s) (x) :
    c ∈ z.fog s.a x ↔ c ∈ z.fog t.a x := by
  standardize with h l; exact Atlas.Chip.fog_of_sub l h x

end Cell

end Params
end OAI.NumberTheory.RankCircuits.Square
