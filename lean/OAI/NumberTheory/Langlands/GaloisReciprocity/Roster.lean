module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat

/-!
# Variables for warmups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

/-- Variables for stations. Weak, strong and horizontal names with
forgetful inclusions (not necessarily injective). -/
structure Roster where
  V : Mat → Type
  S : Mat → Type
  H : Mat → Type
  sv {a} : S a → V a
  hs {a} : H a → S a

namespace Roster

variable (σ : Roster)

/-- Wheel variable (pitched strong). -/
def Local (a : Mat) := ℤ × σ.S a

def hv {a} (x : σ.H a) : σ.V a := σ.sv (σ.hs x)

end Roster


/-- Map on each sort, respecting promotion. -/
structure Roster.Map (σ τ : Roster) where
  v {a} : σ.V a → τ.V a
  s {a} : σ.S a → τ.S a
  h {a} : σ.H a → τ.H a
  v_sv {a} (x : σ.S a) : v (σ.sv x) = τ.sv (s x)
  s_hs {a} (x : σ.H a) : s (σ.hs x) = τ.hs (h x)

namespace Roster.Map

variable {σ τ : Roster} (f : σ.Map τ)

def pitched {a} (x : σ.Local a) : τ.Local a := (x.1, f.s x.2)

theorem v_hv {a} (x : σ.H a) : f.v (σ.hv x) = τ.hv (f.h x) := by
  rw [hv, f.v_sv, f.s_hs, hv]

end Roster.Map

/-- Pointwise-finite rosters coded in a small universe. -/
structure Roster.Code where
  v : Mat → ℕ
  s : Mat → ℕ
  h : Mat → ℕ
  sv {a} : Fin (s a) → Fin (v a)
  hs {a} : Fin (h a) → Fin (s a)

def Roster.Code.book (c : Roster.Code) : Roster where
  V a := Fin (c.v a)
  S a := Fin (c.s a)
  H a := Fin (c.h a)
  sv := c.sv
  hs := c.hs

end OAI.NumberTheory.Langlands.GaloisReciprocity
