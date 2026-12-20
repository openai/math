module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Gauge.Gain
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot

/-!
# Leakage test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Pas

structure Layer (D : Script) (s : Stamp) (ι : Type) where
  block : D.S ⟶ᵢ fixed ι
  t : ι → Option Stamp
  thin (i v) : t i = some v → v.Thin s

variable {D : Script} {s : Stamp} {ι : Type}

def depth (D : Script) : fixed (Option Stamp) ⟶ᵢ fixed ℕ :=
  ★[n := D.n](fun v => v.elim 0 (fun t => t.m n))

def Layer.level (A : Layer D s ι) : D.S ⟶ᵢ fixed ℕ :=
  ★[b := A.block,d := depth D](d ∘ A.t ∘ b)

def Gauge.index (g : Gauge D) : D.S ⟶ᵢ fixed ℕ := ★[p := g.port](fun i => (p.get i).val)

def Slides (g : Gauge D) (lo hi : Layer D s ι) : Prop :=
  ∀ i j, lo.level i ≤ hi.level j + (g.index i - g.index j)

namespace Square
variable (S : Square D)

def curtain (s : S.menu) [Fintype ι] (A : Layer D s.val ι) :=
  S.web s A.block A.t

def LeakLaw : Prop :=
  ∀ (s : S.menu) {ι : Type} [Fintype ι] (g : Gauge D) (lo hi : Layer D s.val ι), Slides g lo hi →
    (S.slot s).gain (S.slot s).base (((S.slot s).act (g.G 0)).map (S.curtain s hi)) ≤
      (S.slot s).gain (S.slot s).base (S.curtain s lo)

end Square

namespace Layer
variable (A : Layer D s ι)

theorem hit (i : ι) (x) (e : A.block x = std i) :
    A.level x = depth D (std (A.t i)) := by
  unfold level; standardize with e; simp [e]

theorem bound (x) : A.level x ≤ Slot.m (std s) D.n := by
  unfold level depth
  standardize
  suffices ∀ i, (A.t i).elim 0 (fun t => t.m _) ≤ _ from this _
  intro i
  cases h : A.t i with
  | none => exact Nat.zero_le _
  | some t =>
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (A.thin i t h).2 (by positivity))

end Layer

end OAI.NumberTheory.ShaFiniteness
