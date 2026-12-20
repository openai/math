/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.PacketLane
public import OAI.NumberTheory.RankCircuits.Pas.Seam
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive} {s : Slot}


namespace Assembly.Cab

def PortEnd (F : Cab z) : Prop :=
  ∀ (s : Slot), s.Good gS → s.ell ≺ 1 →
  ∀ (q : HParam), NS q → ∃ S, Pas.Pool S ∧
  ∀ p : HPrime, p ∈ S →
  ∀ (e : ℕˢ), p.num * e ≼ₐ[Q 2000000] pencilWidth →
  1 ≼ₐ[Q 20000000] z.main.fare p e →
  ∀ (x : ℝˢ) (j : ℤˢ), x ≼ hsqrt s.a →
  (p.nat : ℤˢ) ∣ j →
  (j / shearBase - x) ≺ hsqrt s.a →
  (z.main.engrave s p e (F.move s x q)).nd
    (z.main.engrave s p e (F.torch.gun s (iconst _ j) • F.lamp s q)) ≺ 1
