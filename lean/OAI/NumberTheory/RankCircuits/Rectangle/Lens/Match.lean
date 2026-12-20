/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Room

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

structure LensMatch (_ : Atlas k₀ p n b) (s t : Stamp) (k : ℕ) : Prop where
  small : s.b ≤ b
  tall : t.b ≤ b
  pos : 0 < k
  pair : t.toBand = s.toBand.scale (rho p k)

namespace LensMatch
variable {A} {s t : Stamp} {k : ℕ} (h : A.LensMatch s t k)
include h

lemma lit (c : A.Chip) : c.Lit s ↔ c.Lit t := by
  rw [Chip.Lit,Chip.Lit,h.pair,Mesh.active_scale]

variable {c : A.Chip}

lemma step (l : c.Lit t) :
    (c.room t).j.val = (c.room s).j.val + k := by
  apply (Chip.at_slot l h.tall).unique _ (Chip.slim ..)
  rw [h.pair,Mesh.at_scale]
  exact Chip.at_slot ((h.lit _).mpr l) h.small

lemma lt (l : c.Lit t) : (c.room s).j < (c.room t).j := by
  change (c.room s).j.val < (c.room t).j.val
  rw [h.step l]
  have := h.pos; omega

lemma on (l : c.Lit t) :
    (c.room s).j < (c.room t).j ∧
    (c.room s).m = s.m n ∧ (c.room t).m = t.m n :=
  ⟨h.lt l, Chip.room_on ((h.lit _).mpr l),Chip.room_on l⟩

lemma off (l : ¬ c.Lit t) :
    (c.room s).m = 0 ∧ (c.room t).m = 0 :=
  ⟨Chip.room_off ((h.lit _).not.mpr l),Chip.room_off l⟩

end LensMatch

variable {A}
open Chip in
lemma Chip.same {c : A.Chip} {s w : Stamp} (l : c.Lit s)
    (e : w.toBand = s.toBand) :
    (c.room w).j = (c.room s).j ∧ (c.room w).m = w.m n := by
  refine ⟨?_,room_on (by rw [Lit,e]; exact l)⟩
  simp [room,index,e]

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def LensMatch (s t : Slot) (p : HPrime) (k : ℕˢ) :=
  ★[A := z.atlas p](A.LensMatch s t k)

variable {z} {s t : Slot} {k : ℕˢ}

lemma Pairing.fit (h : z.Pairing s t p k) : z.LensMatch s t p k := by
  have hs := h.low; have ht := h.high
  have i : s.b ≤ z.bar := by trop
  have j : t.b ≤ z.bar := by trop
  have l := h.pos; have a := h.left; have b := h.right
  astd with i j l a b
  refine ⟨i,j,l,Band.ext ?_ ?_⟩
  · rw [Band.a_scale _ (rho_pos ..),a,rho,zpow_natCast]
  · rw [Band.b_scale _ (rho_pos ..),b,rho,zpow_natCast]

lemma LensMatch.lit (h : z.LensMatch s t p k) (c : z.Cell p) :
    c.Lit s ↔ c.Lit t := by
  astd with h; exact h.lit c

end Params
end OAI.NumberTheory.RankCircuits.Square
