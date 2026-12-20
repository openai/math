/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Plates
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Vertical local matrix -/
@[internal] abbrev vertical (p : HPrime) (A : z.mat) : z.localMat p :=
  z.atPrime p (z.vert A)

end Params

namespace Plates
variable {plain : Bool} (z : Plates plain)

@[internal] abbrev FliesB (s : Slot) (p : HPrime) (m n : Mode) (A : z.branch) :=
  z.Flies s p m n (z.atPrime p A)

@[internal] abbrev FliesV (s : Slot) (p : HPrime) (m n : Mode) (A : z.mat) :=
  z.Flies s p m n (z.vertical p A)

/-- Model inclusion. -/
@[internal] abbrev Sub (s : Slot) (p : HPrime) (m n : Mode) :=
  z.Flies s p m n 1

/-- Vertical -/
abbrev ver (s : Slot) (A : z.mat) := z.br s (z.vert A)

/-- Branch -/
abbrev brY (s : Slot) (p : HPrime) (m n : Mode) (A : z.branch) :=
  z.fly s p m n (z.atPrime p A)

/-- Vertical -/
abbrev verY (s : Slot) (p : HPrime) (m n : Mode) (A : z.mat) :=
  z.fly s p m n (z.vertical p A)

/-- Change of model -/
abbrev changeY (s : Slot) (p : HPrime) (m n : Mode) :=
  z.fly s p m n 1

/-- Lens projection low, from potentially wider support -/
def loOn (s t S : Slot) (p : HPrime) :=
  (z.lo s t p).comp (z.resY S s p .canon)

/-- Lens projection high, from potentially wider support -/
def hiOn (s t T : Slot) (p : HPrime) :=
  (z.hi s t p).comp (z.resY T t p .canon)

@[legal] theorem legal_ver : Legal z.ver := by unfold ver; legal
@[legal] theorem legal_brY : Legal z.brY := by unfold brY; legal
@[legal] theorem legal_verY : Legal z.verY := by unfold verY; legal
@[legal] theorem legal_changeY : Legal z.changeY := by unfold changeY; legal
@[legal] theorem legal_loOn : Legal z.loOn := by unfold loOn; legal
@[legal] theorem legal_hiOn : Legal z.hiOn := by unfold hiOn; legal

example : Legal z.Flies := by legal
example : Legal (fun (s : Slot) (t : Slot) (p : HPrime) (x : ℝˢ) =>
    ((z.lo s t p).comp (z.ey s p x)).range.dim) := by legal

end Plates

namespace Params
variable (z : Params)

/-- Hypothesis for the lens operations. Low s, high t, shift k powers. -/
@[internal] def Pairing (s t : Slot) (p : HPrime) (k : ℕˢ) : Prop :=
  z.Live s ∧ z.Live t ∧ z.Has p ∧ 0 < k ∧
    t.a = (p.num ^ k) * s.a ∧ t.b = (p.num ^ k) * s.b

namespace Pairing
variable {z} {s t : Slot} {p : HPrime} {k : ℕˢ}

theorem low (h : z.Pairing s t p k) : z.Live s := h.1
theorem high (h : z.Pairing s t p k) : z.Live t := h.2.1
theorem has (h : z.Pairing s t p k) : z.Has p := h.2.2.1
theorem pos (h : z.Pairing s t p k) : 0 < k := h.2.2.2.1
theorem left (h : z.Pairing s t p k) : t.a = (p.num ^ k) * s.a := h.2.2.2.2.1
theorem right (h : z.Pairing s t p k) : t.b = (p.num ^ k) * s.b := h.2.2.2.2.2

end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
