module

public import OAI.NumberTheory.Langlands.Tile.Defs
public import OAI.LinearAlgebra.Langlands.PrimitiveVec.Prim
public import OAI.NumberTheory.Langlands.Equip.EquipPlus
public import OAI.NumberTheory.Langlands.Stripe

/-!
# Prefix and suffix stripes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

variable {R P S : Type} [CommRing R] [CommRing P] [CommRing S] (T : Tile R P S)

section dot

theorem inj_sub_suf {x y : R} (h : T.top x = T.top y) :
    T.inj (T.suf x - T.suf y) = x - y := by simp [inj_suf, h]

variable {ι : Type} [Fintype ι]

theorem top_dot (x y : ι → R) :
    T.top (x ⬝ᵥ y) = (T.top ∘ x) ⬝ᵥ (T.top ∘ y) := by
  simp [dotProduct]

theorem inj_dot (r : ι → R) (x : ι → S) :
    T.inj ((T.tail ∘ r) ⬝ᵥ x) = r ⬝ᵥ (T.inj ∘ x) := by
  simp [dotProduct, inj_tail_mul]

theorem sub_suf_dot (r : ι → R) {v w : ι → R} (h : T.top ∘ v = T.top ∘ w) :
    T.suf (r ⬝ᵥ v) - T.suf (r ⬝ᵥ w) =
    (T.tail ∘ r) ⬝ᵥ ((T.suf ∘ v) - (T.suf ∘ w)) := by
  apply T.injective
  rw [T.inj_sub_suf (by simp only [T.top_dot, h]), ← dotProduct_sub, T.inj_dot]
  congr 1
  exact (funext fun i ↦ T.inj_sub_suf (congrFun h i)).symm

end dot

/-- The prefix value on a word: reduction of all coordinates. -/
def head {κ ι : Type} (w : κ → ι → R) : κ → ι → P :=
  fun k => T.top ∘ w k

/-- The suffix value on a word. -/
def rest {κ ι : Type} (w : κ → ι → R) : κ → ι → S :=
  fun k => T.suf ∘ w k

variable (κ ι : Type)

theorem equipBoth : Equip (fun w : κ → ι → R => (T.head w, T.rest w)) :=
  ((Equip.equiv T.equiv).pi_pair ι).pi_pair κ

/-- Read full prefix value. -/
def pre : Reading (κ → ι → R) := (T.equipBoth κ ι).left.read

theorem pre_same (w v : κ → ι → R) :
    (T.pre κ ι).part.same w v ↔ T.head w = T.head v := Iff.rfl

variable [Finite κ] [Finite ι] [Finite R]

/-- Read prefix positions from trivial base. -/
def preStripe : Stripe (κ → ι → R) (κ → ι → P) where
  base := ⊥
  x := T.head
  equip := ((T.equipBoth κ ι).left.pair_trivial (Reading.equip ⊥)
    (fun _ _ => Quotient.sound trivial)).swap

@[simp]
theorem full_preStripe : (T.preStripe κ ι).full = T.pre κ ι := by
  ext w v
  simp [Stripe.full_same, preStripe, pre_same]

/-- Read suffix positions from prefix base. -/
def sufStripe : Stripe (κ → ι → R) (κ → ι → S) where
  base := T.pre κ ι
  x := T.rest
  equip := (T.equipBoth κ ι).weaken ((T.pre κ ι).equip) ((T.equipBoth κ ι).right)
    (fun _ _ h => Quotient.sound h) (fun _ _ h => h)

@[simp]
theorem full_sufStripe : (T.sufStripe κ ι).full = ⊤ := by
  refine top_unique (Reading.le_def.mpr ?_)
  rw [Partn.le_def]
  intro x y h
  obtain ⟨hp, hs⟩ := (Stripe.full_same ..).mp h
  exact funext fun k => funext fun i => T.equiv.injective
    (Prod.ext (congrFun (congrFun ((T.pre_same ..).mp hp) k) i)
      (congrFun (congrFun hs k) i))

variable {κ ι} [Finite P]

/-- Reading a function of the prefix. -/
def through (r : Reading (κ → ι → P)) : Reading (κ → ι → R) :=
  (T.equipBoth κ ι).left.pre r

omit [Finite R] in
theorem through_same (r : Reading (κ → ι → P)) (w v) :
    (T.through r).part.same w v ↔ r.part.same (T.head w) (T.head v) :=
  Equip.pre_same ..

omit [Finite R] in
theorem through_le_pre (r : Reading (κ → ι → P)) : T.through r ≤ T.pre κ ι := by
  rw [Reading.le_def, Partn.le_def]
  intro w v h
  rw [through_same, (T.pre_same ..).mp h]

end OAI.NumberTheory.Langlands.Tile
