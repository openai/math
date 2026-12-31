module

public import OAI.NumberTheory.Langlands.LatticeModifications.Diagonal
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial

/-!
# Packing carriers and bills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac

universe u

structure Depot (I : Type*) where
  racks : I → Type
  [finite : ∀ i, Fintype (racks i)]

attribute [instance] Depot.finite

namespace Depot

open CategoryTheory.Langlands

variable {I : Type u} (P : Depot I)

/-- A ceiling (cash) and an array of fees. Fees may be negative,
giving extra lowering on that rack. -/
structure Table where
  cash : ℝ
  nonneg : 0 ≤ cash
  fee : ∀ i, P.racks i → ℝ
  le (i r) : fee i r ≤ cash

namespace Table

variable {P}

def Adds (x y z : P.Table) : Prop :=
  z.cash = x.cash + y.cash ∧ ∀ i r, z.fee i r = x.fee i r + y.fee i r

end Table

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  {U : UFrame I} (v : Viewport U) (X : Aerial C)

abbrev bus (i) := Diagonal.carrier (P.racks i) (X.bus v i)

section table

variable {P}

def Table.rate (t : P.Table) (i r) := v.width i * (t.cash - t.fee i r)

lemma Table.rate_nonneg (t : P.Table) (i r) : 0 ≤ t.rate v i r :=
  mul_nonneg (v.width_pos i).le (sub_nonneg.mpr (t.le i r))

def Table.check (t : P.Table) (i) : Mor (P.bus v X i) (X.bus v i) :=
  Diagonal.bill _ (t.rate v i)

end table

variable [∀ i, Measured (C i)] [Serre.Available.{u}]

abbrev base := (X.sound v).base (P.bus v X)

abbrev shutter := (X.sound v).shutter (P.bus v X)

abbrev Pic := Snapshot (P.shutter v X)

abbrev sub := (X.sound v).sub (X := P.bus v X)

def Table.bill {P : Depot I} (t : P.Table) : Mor (P.base v X) (X.base v) :=
  (X.sound v).map (t.check v X)

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  {X} {Y Z : Aerial C} (s : Aerial.Sends X Y Z)

def arrow (i) : Mor (P.bus v Z i) (P.bus v X i ⋆ₒ P.bus v Y i) :=
  Diagonal.arrow (P.racks i) (prefArrow (v.W i) (s.send i))

def split :
    SnapSplit (P.shutter v X) (P.shutter v Y) (P.shutter v Z) where
  ram := (X.sound v).ram (Y.sound v) (Z.sound v) (fun i => (P.arrow v s i).staram)
  balanced t := RAM.ultraDual_balanced (P.base v X) (P.base v Y) (P.base v Z)
    (fun i => (P.arrow v s i).staram)
    (fun i => tau (v.width i * t) (P.bus v X i))
    (fun i => tau (v.width i * t) (P.bus v Y i))
    (fun i => tau (v.width i * t) (P.bus v Z i))
    (fun _ => ⟨fun _ _ _ => Mor.staram_tau_left _ _ _ _ _,
      fun _ _ _ => Mor.staram_tau_right _ _ _ _ _⟩)

lemma compat {x y z : P.Table} (h : Table.Adds x y z) :
    (s.split v).ram.Compat (P.split v s).ram
      (x.bill v X).pull (y.bill v Y).pull (z.bill v Z).push := by
  refine RAM.ultraDual_compat (X.base v) (Y.base v) (Z.base v) (s.raw v)
    (P.base v X) (P.base v Y) (P.base v Z) (fun i => (P.arrow v s i).staram)
    (x.check v X) (y.check v Y) (z.check v Z) fun i => ?_
  refine (P.arrow v s i).staram_compat (prefArrow _ _) (Diagonal.square_bill _ _ _ _
    (x.rate_nonneg v i) (y.rate_nonneg v i) fun r => ?_)
  rw [Table.rate, Table.rate, Table.rate, h.1, h.2, add_sub_add_comm, mul_add]

end Depot

namespace Sound

variable {I : Type u} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
    [Serre.Available.{u}] (A : Sound U)
    {X Y : ∀ i, C i}

lemma push_lower (f : ∀ i, Mor (X i) (Y i)) (t) (x : A.Pic X) :
    Snapshot.push (A.shutter Y) (A.map f) (lower t x) =
      lower t (Snapshot.push (A.shutter Y) (A.map f) x) := by
  apply Snapshot.ext
  rw [Snapshot.val_push, Snapshot.val_lower, Snapshot.val_lower, Snapshot.val_push]
  obtain ⟨y, hy⟩ := A.sub_surjective x.val
  simp only [← hy, shutter, ← sub_push]
  congr 1
  funext i
  rw [← Mor.seq_push, ← Mor.seq_push, tau_nat]

end Sound

end OAI.NumberTheory.Langlands.LatticeModifications
