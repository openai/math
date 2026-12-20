module

public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Archimedean torus grids

Adapted after `RankCircuits.EC.Torus` in arbitrary dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev Xtor (dim : ℕ) := Fin (2 * dim) → UnitAddCircle

def gridV (dim d : ℕ) : AddSubgroup (Xtor dim) := (nsmulAddMonoidHom d).ker

abbrev GridV (dim d : ℕ) := ↥(gridV dim d)

variable {dim n m : ℕ}

lemma mem_gridV {x : Xtor dim} : x ∈ gridV dim n ↔ n • x = 0 := Iff.rfl

lemma gridV_mono (h : n ∣ m) : gridV dim n ≤ gridV dim m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_gridV, mul_comm n k, mul_smul, mem_gridV.mp hx, smul_zero]

namespace GridV

def inc (h : n ∣ m) : GridV dim n →+ GridV dim m :=
  AddSubgroup.inclusion (gridV_mono h)

@[simp]
lemma coe_inc (h : n ∣ m) (x : GridV dim n) : (inc h x : Xtor dim) = x := rfl

lemma val_killed (x : GridV dim n) : n • (x : Xtor dim) = 0 := x.property

lemma killed (x : GridV dim n) : n • x = 0 := Subtype.ext x.val_killed

variable [NeZero n]

def vec : (Fin (2 * dim) → ZMod n) →+ GridV dim n where
  toFun v := ⟨fun i => ZMod.toAddCircle (v i), by
    rw [mem_gridV]
    funext i
    rw [Pi.smul_apply, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
    rfl⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ZMod.toAddCircle _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero ZMod.toAddCircle)

lemma vec_bijective : Function.Bijective (vec (dim := dim) (n := n)) := by
  constructor
  · intro v w h
    funext i
    exact ZMod.toAddCircle_injective n (congrFun (congrArg Subtype.val h) i)
  intro x
  have hx (i) : ∃ z : ZMod n, ZMod.toAddCircle z = x.val i := by
    have hxi : n • x.val i = 0 := congrFun x.val_killed i
    obtain ⟨k,-,e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hxi
    rw [mul_one] at e
    exact ⟨k, (ZMod.toAddCircle_natCast _).trans e⟩
  choose v hv using hx
  exact ⟨v, Subtype.ext (funext hv)⟩

def ofCoord : (Fin (2 * dim) → ZMod n) ≃+ GridV dim n :=
  AddEquiv.ofBijective vec vec_bijective

@[simp]
lemma coord_val (v : Fin (2 * dim) → ZMod n) (i) :
    (ofCoord v).val i = ZMod.toAddCircle (v i) := rfl

instance : Fintype (GridV dim n) := Fintype.ofEquiv _ ofCoord.toEquiv

lemma card : Fintype.card (GridV dim n) = n ^ (2 * dim) := by
  rw [← Fintype.card_congr ofCoord.toEquiv]
  simp [ZMod.card]

end GridV
end OAI.NumberTheory.ShaFiniteness
