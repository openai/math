module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Act
-- OAI.NumberTheory.EllipticRank: pointed payload quotient instead of all permutations
-- (and extra spare signals).
public import OAI.NumberTheory.RankCircuits.HGrid
public import OAI.NumberTheory.RankCircuits.HZMod
public import OAI.NumberTheory.RankCircuits.Igneous.Deck
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq

namespace Rack

variable {E : Env}

-- Ensure Fintype over bits.
scoped instance radixNeZero (E : EC.Base) : NeZero E.ℓ := ⟨E.ell.prop.pos.ne'⟩

variable (r : Rack) (u : Job E)

/-- Marker torus block. -/
abbrev Marks := r.Marker → ZMod u.d

/-- Bits block. -/
abbrev Bits (r : Rack) (E : Env) := r.Bit → ZMod E.ℓ

/-- Row letter type at level i. -/
abbrev Letter (i : r.Level) := Grid (r.side u i)

/-- Slot signals. -/
abbrev Letters := (row : r.Row) → r.Letter u row.1

/-- Deck reservoir letter. -/
abbrev Dummy := ZMod (r.step u ^ 48)

abbrev Soundings := Fin r.radio.echoes → ZMod u.d

abbrev Annex := r.Marks u × r.Soundings u

/-- Packet probability space. -/
abbrev Packet := r.Marks u × r.Bits E × r.Letters u × r.Dummy u × r.Annex u

example : Finite (r.Packet u) := by infer_instance

abbrev Registry := r.Axis → Grid u.d
namespace Radio

/-- Dirty PIR scratch. -/
abbrev Dirt := Fin (2^r.radio.dirty)

/-- Ticket for sampling a channel. -/
abbrev Coin := Fin (2^r.radio.flips)

/-- Bank of coupons (4 tickets each). -/
abbrev Bank := Fin r.radio.slips → ((Coin r × Coin r) × (Coin r × Coin r))

/-- Single packet with channel bank. -/
abbrev Feed := r.Packet u × Bank r

/-- Source for AEP. Includes main packet and auxiliary copies. -/
abbrev Feedstock := Feed r u × (Fin r.radio.rooms → Feed r u)

def wordLength : ℕ :=
  ⌈(r.radio.aepBatch : ℝ) * (Real.log (Nat.card (Feedstock r u)) / Real.log 2)
    + Real.sqrt r.radio.aepBatch⌉₊

abbrev Button := Fin (wordLength r u)

abbrev Blob := Button r u → Bool

/-- XTR lanes per actor shift. -/
abbrev Reel := Fin r.radio.replicas → Blob r u × Bool

open Equiv

/-- Packet recoding on distinguished feed. -/
def feed : Perm (r.Packet u) →* Perm (Feedstock r u) where
  toFun p := prodCongr (prodCongr p (Equiv.refl _)) (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def repeater : Perm (Blob r u) →* Perm (Reel r u) where
  toFun p := arrowCongr (Equiv.refl _) (prodCongr p (Equiv.refl _))
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def encode : Perm (Feedstock r u) →* Perm (Blob r u) :=
  XTR.AEP.act _ _ r.radio.aepBatch

end Radio
open Radio

/-- Env cell pointed payload (scratch and XTR lane). -/
def Pod := Dirt r × Reel r u

instance : Finite (r.Pod u) := by unfold Pod; infer_instance
instance : Nonempty (r.Pod u) := by unfold Pod; infer_instance

def radioIn : Equiv.Perm (Reel r u) →* Equiv.Perm (r.Pod u) where
  toFun p := Equiv.prodCongr (Equiv.refl _) p
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

variable {r u} in
/-- Packet action on payload. -/
def hearPod : Equiv.Perm (r.Packet u) →* Equiv.Perm (r.Pod u) :=
  (radioIn r u).comp ((repeater r u).comp ((encode r u).comp (feed r u)))

/-- Register action's lane block (independent of frame etc.). -/
abbrev Cell := r.Registry u × r.Pod u

variable {r u}

/-- Column multiplier at given packet signals. -/
def signal (t : r.Marks u) (b : r.Bits E) : r.Col → ℤ
  | .inl k => (t k).val
  | .inr j => (b j).val

variable (r u) in
/-- Resolution chop. -/
def chop (i : r.Level) : Grid u.d →+ r.Letter u i where
  toFun p := ⟨r.cut u i • (p : Pt), by
    change r.side u i • (r.cut u i • (p : Pt)) = 0
    rw [← mul_smul, Rack.side_cut, Grid.val_killed]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

/-- Modulated shift. -/
def modulate (t : r.Marks u) (b : r.Bits E) : r.Registry u →+ r.Letters u where
  toFun ρ row := r.chop u row.1 (∑ c, signal t b c • ρ (row, c))
  map_zero' := by funext row; simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, map_zero]
  map_add' := by intros; funext row; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, map_add]

def advance (ρ : r.Registry u) : Equiv.Perm (r.Packet u) where
  toFun
    | (t,b,x,d,s) => (t,b,x + modulate t b ρ,d,s)
  invFun
    | (t,b,x,d,s) => (t,b,x - modulate t b ρ,d,s)
  left_inv := by rintro ⟨t,b,x,d,s⟩; simp
  right_inv := by rintro ⟨t,b,x,d,s⟩; simp

theorem advance_add (ρ σ : r.Registry u) :
    advance (ρ + σ) = advance ρ * advance σ := by
  apply Equiv.ext
  rintro ⟨t,b,x,d,s⟩
  simp [advance, add_assoc, add_comm (modulate t b σ)]

/-- Translation by a registry element. -/
def cellShift (ρ : r.Registry u) : Equiv.Perm (r.Cell u) :=
  Equiv.prodCongr (Equiv.addLeft ρ) (Equiv.refl _)

/-- Observed payload. -/
def observe (a : r.Cell u) : r.Pod u :=
  hearPod (advance a.1) a.2

theorem observe_cellShift (ρ : r.Registry u) (a : r.Cell u) :
    observe (cellShift ρ a) = hearPod (advance ρ) (observe a) := by
  change hearPod (advance (ρ + a.1)) a.2 = _
  rw [advance_add, map_mul]; rfl

/-- Lift a register, observed payload pair to a cell. -/
def packCell (ρ : r.Registry u) (ω : r.Pod u) : r.Cell u :=
  (ρ, (hearPod (advance ρ)).symm ω)

@[simp] theorem fst_packCell (ρ : r.Registry u) (ω : r.Pod u) :
    (packCell ρ ω).1 = ρ := rfl

@[simp] theorem observe_packCell (ρ : r.Registry u) (ω : r.Pod u) :
    observe (packCell ρ ω) = ω := Equiv.apply_symm_apply _ _

@[simp] theorem packCell_observe (a : r.Cell u) :
    packCell a.1 (observe a) = a :=
  Prod.ext rfl (Equiv.symm_apply_apply _ _)

theorem cell_ext {a b : r.Cell u} (hf : a.1 = b.1) (ho : observe a = observe b) :
    a = b :=
  calc
    _ = packCell a.1 (observe a) := (packCell_observe _).symm
    _ = packCell b.1 (observe b) := by rw [hf,ho]
    _ = _ := packCell_observe _

end Rack

open scoped Rack

variable (E : Env)

/-- Master grid. -/
abbrev GridM := HGrid (masterN E)

instance : NeZero (masterN E) := ⟨(masterN_pos E).ne'⟩
instance (i : Level) : NeZero (sideN E i) := ⟨by standardize; exact NeZero.ne _⟩
@[internal] def radix : ℕˢ := std E.ℓ
instance : NeZero (radix E) := ⟨by standardize; exact NeZero.ne _⟩

abbrev Marks := Marker ⟶ᵢ HZMod (masterN E)
abbrev Bits := Bit ⟶ᵢ HZMod (radix E)

abbrev Letter (i : Level) := HGrid (sideN E i)
@[internal] def Letters : Obj := ★[r := rack, u := job E](r.Letters u)
@[internal] def letter (x : Letters E) (r : Row) : Letter E (rowLevel r) := ★(x r)

abbrev Dummy := HZMod (stepN E ^ 48)
instance : NeZero (stepN E) := ⟨by standardize; exact NeZero.ne _⟩

/-- Packet. -/
@[internal] def Packet : Obj := ★[r := rack, u := job E](r.Packet u)

instance : HFinite (Letters E) := by standardize; infer_instance
instance : Nonempty (Letters E) := by standardize; infer_instance
instance : HFinite (Packet E) := by standardize; infer_instance
instance : Nonempty (Packet E) := by standardize; infer_instance

@[internal] def Pod : Obj := ★[r := rack, u := job E](r.Pod u)

instance : HFinite (Pod E) := by standardize; infer_instance
instance : Nonempty (Pod E) := by standardize; infer_instance

abbrev Registry := Axis ⟶ᵢ GridM E
abbrev Cell := Registry E ×ᵢ Pod E

example : HFinite (Cell E) := inferInstance
example : HFinite (Marks E) := inferInstance
example : HFinite (Bits E) := inferInstance
example : HFinite (Dummy E) := inferInstance

variable {E}

@[internal] def marks (x : Packet E) : Marks E := ★(x.1)
@[internal] def bits (x : Packet E) : Bits E := ★(x.2.1)
@[internal] def letters (x : Packet E) : Letters E := ★(x.2.2.1)
@[internal] def dummy (x : Packet E) : Dummy E := ★(x.2.2.2.1)
@[internal] def spare (x : Packet E) : Marks E := ★(x.2.2.2.2.1)

@[internal] def chop (i : Level) (z : GridM E) : Letter E i :=
  ★[r := rack, u := job E](r.chop u i z)

@[internal] def advance (ρ : Registry E) : HPerm (Packet E) := ★(Rack.advance ρ)

@[internal] def cellShift (ρ : Registry E) : HPerm (Cell E) := ★(Rack.cellShift ρ)

@[internal] def hearPod (p : HPerm (Packet E)) : HPerm (Pod E) := ★(Rack.hearPod p)

@[internal] def observe (a : Cell E) : Pod E := ★(Rack.observe a)

@[internal] def packCell (ρ : Registry E) (ω : Pod E) : Cell E :=
  ★(Rack.packCell ρ ω)

theorem observe_cellShift (ρ : Registry E) (a : Cell E) :
    observe (cellShift ρ a) = hearPod (advance ρ) (observe a) := by
  standardize; exact Rack.observe_cellShift ..

@[simp] theorem fst_packCell (ρ : Registry E) (ω : Pod E) :
    ifst (packCell ρ ω) = ρ := by standardize; rfl

@[simp] theorem observe_packCell (ρ : Registry E) (ω : Pod E) :
    observe (packCell ρ ω) = ω := by standardize; exact Rack.observe_packCell ..

@[simp] theorem packCell_observe (a : Cell E) :
    packCell (ifst a) (observe a) = a := by
  standardize; exact Rack.packCell_observe ..

-- In scope here for Cell and other products.
universe u v
scoped instance {A : Obj.{u}} {B : Obj.{v}} [a : Nonempty A] [b : Nonempty B] :
    Nonempty (A ×ᵢ B) := by standardize with a b; infer_instance
scoped instance {A : Obj.{u}} {B : Obj.{v}} [b : Nonempty B] :
    Nonempty (A ⟶ᵢ B) := by standardize with b; infer_instance

example : Nonempty (Cell E) := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
