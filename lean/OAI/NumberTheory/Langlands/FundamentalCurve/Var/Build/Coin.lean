module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge

/-!
# Packets: badge money
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

variable {J : Type} [Fintype J]

/-- Inactive cell of stationary width. -/
structure Quiet {α : Type} [Fintype α] (c : Chip T α) : Prop where
  silent : ∀ j, (c.ray j).wave = 0
  nopay : c.full = none
  fixed : ∀ i, c.w i = c.k

/-- A packet for marking an anchor. -/
structure Coin (T : System t) (J : Type) [Fintype J] where
  pin : J → Chip T Unit
  intra : J → J → LProfile G
  cross : J → J → LProfile G
  false_pin j : (pin j).many = false
  pureIn j k : T.pure (intra j k)
  pureCross j k : T.pure (cross j k)
  revIn j k : (intra j k).rev = intra k j
  revCross j k : (cross j k).rev = cross k j
  diag j : intra j j = 0
  quiet {j k} : cross j k ≠ 0 → Quiet (pin j)
  pay : World R clock
  board : Board T.d J pay
  good : board.Good (fun i j ↦ (pin j).layout i)
  one : len _ pay = 1
  pos : ∀ j, 0 < (pin j).bonus
  extra : ℝ

variable {α ι κ : Type}
namespace Coin
variable (C : Coin T J)

lemma quiet' {j k} (h : C.cross j k ≠ 0) : Quiet (C.pin k) :=
  C.quiet (k := j) (fun e ↦ h (by rw [← C.revCross,e];simp))

def scale := ∏ j, (C.pin j).bonus
lemma scale_pos : 0 < C.scale := Finset.prod_pos fun _ _ ↦ C.pos _

open Rule Finset

def clasp (b : J → ι) : Rule T.d ι :=
  univ.inf fun j ↦ univ.inf fun k ↦ cable (b j) (b k) (fun _ ↦ C.intra j k)

def bridge (b d : J → ι) : Rule T.d ι :=
  univ.inf fun j ↦ univ.inf fun k ↦ cable (b j) (d k) (fun _ ↦ C.cross j k)

lemma relabel_clasp (b : J → ι) (f : ι → κ) :
    (C.clasp b).relabel f = C.clasp (f ∘ b) := by
  simp [clasp]

lemma relabel_bridge (b d : J → ι) (f : ι → κ) :
    (C.bridge b d).relabel f = C.bridge (f ∘ b) (f ∘ d) := by
  simp [bridge]

lemma clasp_on [Fintype ι] {b} {S : Set ι} (h : ∀ j, b j ∈ S) :
    (C.clasp b).On S :=
  On.infs fun j _ ↦ On.infs fun k _ ↦ On.cable (h j) (h k) _

lemma bridge_on [Fintype ι] {b d} {S : Set ι}
    (h : ∀ j, Quiet (C.pin j) → b j ∈ S ∧ d j ∈ S) :
    (C.bridge b d).On S := by
  refine On.infs fun j _ ↦ On.infs fun k _ ↦ ?_
  by_cases e : C.cross j k = 0
  · rw [e,cable_zero]; exact On.top
  · exact On.cable (h j (C.quiet e)).1 (h k (C.quiet' e)).2 _

/-- Constraint on a single anchor. -/
def mark (x : ι) (b : J → ι) := curtain C.pin (fun _ ↦ x) b ⊓ C.clasp b

lemma relabel_mark (x : ι) (b) (f : ι → κ) :
    (C.mark x b).relabel f = C.mark (f x) (f ∘ b) := by
  simp [mark, relabel_clasp, relabel_curtain]
  rfl

@[instance_reducible]
def mount [Fintype α] (j : J) (x : α) : Chip T α :=
  (C.pin j).place ⟨(fun _ ↦ x), fun _ _ _ ↦ rfl⟩

lemma mounted [Fintype α] (x : α) (a : α → ι) (b) :
    C.mark (a x) b =
      curtain (fun j ↦ C.mount j x) a b ⊓ C.clasp b := by
  simp only [mark, mount, curtain, Chip.arm_place]; rfl

@[instance_reducible]
def badge : Badge (palette T) where
  coin := C.pay
  scale := C.scale
  extra := C.extra
  stitch := (C.board.pair C.board).eval (C.bridge Sum.inl Sum.inr)
  solo m x := ((deck m).pair C.board).eval
    ((play m).relabel Sum.inl ⊓ C.mark (.inl (.inl x)) Sum.inr)

end Coin
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
