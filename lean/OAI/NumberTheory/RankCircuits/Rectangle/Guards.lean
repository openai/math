/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Station
public import OAI.NumberTheory.RankCircuits.NSA.Between

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

@[trop_trigger Scale.v] theorem gaps_mid {G H : Scale} (h : G < H) :
    (1 ≺ₐ[(G.mid H).v] H.v) ∧ (1 ≺ₐ[G.v] (G.mid H).v) :=
  (Scale.mid_gap h).symm

namespace Params
variable (z : Params)

def basic := z.u.mid (Scale.of z.bar (by trop [z.r.below]))
def bigger := z.basic.mid (Scale.of z.bar (by trop [z.r.below]))

/-- Width scale intermediate between user parameters and the bar. Extra
headroom in roomy trials. -/
def d := bif z.roomy then z.bigger else z.basic

@[trop_trigger Scale.v] theorem gaps_basic :
    z.u < z.basic ∧ (1 ≺ₐ[z.basic.v] z.bar) := by
  unfold basic; trop

@[trop_trigger Scale.v] theorem gaps_bigger :
    z.basic < z.bigger ∧ (1 ≺ₐ[z.bigger.v] z.bar) := by
  unfold bigger; trop

theorem basic_le : z.basic ≤ z.d := by
  unfold d
  cases z.roomy
  · exact le_rfl
  · exact z.gaps_bigger.1.le

/-- Width sufficient for 'big' evaluations (mounts). -/
def floorWide := (z.u.mid z.basic).v

/-- Allow slots up to here. -/
def slotCap := (z.u.mid (z.u.mid z.basic)).v

@[trop_trigger Scale.v] theorem gaps_d :
    z.u < z.d ∧ (1 ≺ₐ[z.d.v] z.bar) := by
  unfold d
  cases z.roomy <;> simp only [Bool.cond_true,Bool.cond_false] <;> trop

@[trop_trigger floorWide] theorem gaps_floorWide :
    1 < z.floorWide ∧ (1 ≺ₐ[z.u.v] z.floorWide) ∧ (1 ≺ₐ[z.floorWide] z.d.v) := by
  unfold floorWide; trop [z.basic_le]

@[trop_trigger slotCap] theorem gaps_slotCap :
    1 < z.slotCap ∧ (1 ≺ₐ[z.u.v] z.slotCap) ∧ (1 ≺ₐ[z.slotCap] z.floorWide) := by
  unfold slotCap floorWide; trop

/-- Slot used by the plates. Always holds for user slots (`s.Mod z.u`). -/
@[internal, trop_unfold] def Live (s : Slot) :=
  s.b ≤ z.slotCap ∧ s.a⁻¹ ≤ z.slotCap ∧ s.t ≤ z.slotCap

@[trop_trigger HB.b] theorem b_le (s : Slot) : s.I.b ≤ 2 * s.a := s.b_le

theorem live {s : Slot} (hs : s.Mod z.u) : z.Live s := by trop

variable {z}

theorem Live.mono {s t : Slot} (hs : z.Live s) (e : t ≤ s) : z.Live t := by
  obtain ⟨u,v⟩ := (Slot.le_def ..).mp e
  obtain ⟨a,b⟩ := HB.subset.mp u
  exact ⟨b.trans hs.1,(inv_anti₀ s.a_pos a).trans hs.2.1,v.trans hs.2.2⟩

theorem Live.mod {s : Slot} (hs : z.Live s) : s.Mod z.d := by trop

/-- Allowable section width. -/
@[trop_unfold] def Width (z : Params) (x : ℝˢ) := 0 ≤ x ∧ z.d.Mod x

/-- Width large enough for mounting. -/
@[trop_unfold] def Wide (z : Params) (x : ℝˢ) :=
  z.Width x ∧ z.floorWide ≤ x

theorem Live.mu {s : Slot} (hs : z.Live s) : z.Width s.mu := by trop
theorem Live.lt {s : Slot} (hs : z.Live s) : s.mu < z.floorWide := by trop

theorem Wide.width {x} (hw : z.Wide x) : z.Width x := hw.1

theorem width_zero (z : Params) : z.Width 0 := by trop

/-- Slot order is a power of two. -/
@[internal] def Dyad (z : Params) (s : Slot) :=
  ∃ k : ℕˢ, s.m z.n = 2 ^ k

end Params
end OAI.NumberTheory.RankCircuits.Square
