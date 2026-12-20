/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.PacketLane
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave
public import OAI.NumberTheory.RankCircuits.VF.Dawn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF
set_option synthInstance.maxSize 4096

/-- Working rate range. -/
@[trop_unfold] def PriceRate (r : ℝˢ) :=
  Q 10000000 ^ (18:ℕ) ≤ r ∧ r ≤ Q 10000000 ^ (20:ℕ)

/-- Billing width. -/
@[internal, trop_unfold] def widthBill (r : ℝˢ) := r * hlog (Q 10000001)

/-- Rebating VL exponent. -/
@[internal] def shallow (r : ℝˢ) (p : HPrime) : ℕˢ :=
  ★[x := r * pencilWidth / (8*p.num)](⌈x⌉₊)

@[trop_trigger hnatCast]
theorem shallow_est (r : ℝˢ) (p : HPrime) :
    let x := r * pencilWidth / (8*p.num)
    x ≤ shallow r p ∧ (shallow r p : ℝˢ) ≤ max x 0 + 1 := by
  standardize
  exact ⟨Nat.le_ceil _, le_trans (Nat.cast_le.mpr (Nat.ceil_mono (le_max_left _ 0)))
      (Nat.ceil_lt_add_one (le_max_right _ 0)).le⟩

variable [PlaceAPI]

/-- One one-way comparison with a positive-width budget. -/
structure Ticket (z : Archive) (s : Slot) (r : ℝˢ) where
  src : Output z
  tgt : Output z
  dawnSrc : Dawn src
  dawnTgt : Dawn tgt
  f : (z.main.X s).Aut
  stable : ∀ t, z.main.Stable s pin ((f • src.Y s).cut t)
  cost : (z.main.slot s 0 z.fixture.base).Budget z.main.u
    (z.main.slot s (widthBill r) z.fixture.base) f.hom (Q 10000000)

namespace Ticket

variable {z : Archive} {s : Slot} {r : ℝˢ} (a : Ticket z s r)

def cold := (a.f • a.src.Y s).ntail (a.tgt.Y s) 0

def hot (p : HPrime) :=
  let D := z.main.engrave s p (shallow r p)
  (D (a.f • a.src.Y s)).ntail (D (a.tgt.Y s)) 0

@[legal] theorem legal_hot : Legal a.hot := by unfold hot; legal

end Ticket

/-- Target relative rebate. No prior boundedness of the cold scores. -/
def Relative (z : Archive) : Prop :=
  ∀ {s : Slot}, s.Good gS → s.ell ≺ 1 → ∀ {r}, PriceRate r →
  ∀ (a b : Ticket z s r), ∀ {S}, Pool S →
    ∃ p ∈ S, ∃ u : z.main.G.R, u =ₐ[2] 1 ∧
      u * (a.cold^2 + b.cold^2) ≤ₐ[2] a.hot p ^ 2 + b.hot p ^ 2
